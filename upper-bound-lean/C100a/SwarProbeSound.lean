module

public import C100a.SwarCoreSound
public import C100a.ProbeHelpers
public import C100a.PlaneGeom
import Mathlib.Tactic
import C100a.BesselODE

/-!
# Soundness Proofs for `C_100a v2.1` (`SwarProbe` & `ProbeHelpers`)

Proves:
1. Carry-free Word-Map (`WM`) merging, `checkWMZero`, `checkWMSum`, `evalWM`, `evalMCFromSos`.
2. Pairwise congruence (`checkPairListCong_sound`, `exists_rigid2_of_checkPairListCong`).
3. Knuth delta-swap permutation (`applyResolvedSwaps`, `selSortSwaps`, `scatterSwaps`, `sliceHiRec`, `sideToWM`).
4. 4096-lane SWAR leaf checker (`checkSwarShard12_sound`).
5. Multi-lane SWAR active bridge checker (`checkBridgeShard_sound`).
-/

@[expose] public section

namespace C100a

/-! ## 1. Pairwise Congruence -/

theorem dist2V2Pure_eq (a b : Int × Int × Int × Int) : dist2V2Pure a b = dist2V2 a b := rfl

theorem checkPairListCong_sound : ∀ (pu pv : List (Int × Int × Int × Int)),
    checkPairListCong pu pv = true →
    pu.length = pv.length ∧
    ∀ i j, i < pu.length → j < pu.length →
      dist2V2 (pu.getD i (0,0,0,0)) (pu.getD j (0,0,0,0)) =
      dist2V2 (pv.getD i (0,0,0,0)) (pv.getD j (0,0,0,0)) := by
  intro pu; induction pu with
  | nil =>
      intro pv h; cases pv with
      | nil => exact ⟨rfl, fun _ _ h => by simp at h⟩
      | cons _ _ => simp [checkPairListCong, checkPairListCong.go] at h
  | cons x xs ih =>
      intro pv h; cases pv with
      | nil => simp [checkPairListCong, checkPairListCong.go] at h
      | cons y ys =>
          simp only [checkPairListCong, checkPairListCong.go, Bool.and_eq_true] at h
          have hrow : ∀ (a b : List (Int × Int × Int × Int)),
              checkPairListCong.go.row x y a b = true →
              a.length = b.length ∧ ∀ k, k < a.length →
                dist2V2 x (a.getD k (0,0,0,0)) = dist2V2 y (b.getD k (0,0,0,0)) := by
            intro a; induction a with
            | nil => intro b hr; cases b with | nil => exact ⟨rfl, fun _ h => by simp at h⟩ | cons _ _ => simp [checkPairListCong.go.row] at hr
            | cons a0 ar iha =>
                intro b hr; cases b with
                | nil => simp [checkPairListCong.go.row] at hr
                | cons b0 br =>
                    simp only [checkPairListCong.go.row, Bool.and_eq_true, beq_iff_eq] at hr
                    obtain ⟨hlr, hkr⟩ := iha br hr.2
                    refine ⟨by simp [hlr], fun k hk => ?_⟩
                    cases k with
                    | zero => simpa [dist2V2Pure_eq] using hr.1
                    | succ k' => simpa using hkr k' (by simp at hk; omega)
          obtain ⟨hl, hij⟩ := ih ys h.2
          obtain ⟨_, hxr⟩ := hrow xs ys h.1
          have hsym : ∀ p q, dist2V2 p q = dist2V2 q p := fun p q => by unfold dist2V2; ext <;> dsimp only <;> ring
          refine ⟨by simp [hl], fun i j hi hj => ?_⟩
          cases i with
          | zero => cases j with
              | zero => unfold dist2V2; simp
              | succ j' => simpa using hxr j' (by simp at hj; omega)
          | succ i' => cases j with
              | zero => simpa [hsym] using hxr i' (by simp at hi; omega)
              | succ j' => simpa using hij i' j' (by simp at hi; omega) (by simp at hj; omega)

theorem exists_rigid2_of_checkPairListCong {pu pv : List (Int × Int × Int × Int)}
    (h : checkPairListCong pu pv = true) :
    pu.length = pv.length ∧ ∃ (t₀ : ℝ × ℝ) (θ₀ : ℝ) (r₀ : Bool),
      ∀ (i : Nat), i < pu.length →
        rigid2 t₀ θ₀ r₀ (ptV2 (pu.getD i (0,0,0,0))) = ptV2 (pv.getD i (0,0,0,0)) := by
  obtain ⟨hl, hdist⟩ := checkPairListCong_sound pu pv h
  refine ⟨hl, ?_⟩
  let u : Fin pu.length → ℝ × ℝ := fun a => ptV2 (pu.getD a.val (0,0,0,0))
  let v : Fin pu.length → ℝ × ℝ := fun a => ptV2 (pv.getD a.val (0,0,0,0))
  have hd : ∀ a b : Fin pu.length, sqDist2 (u a) (u b) = sqDist2 (v a) (v b) := fun a b => by
    have h1 := ptV2_sqDist (pu.getD a.val (0,0,0,0)) (pu.getD b.val (0,0,0,0))
    have h2 := ptV2_sqDist (pv.getD a.val (0,0,0,0)) (pv.getD b.val (0,0,0,0))
    have h3 := hdist a.val b.val a.isLt b.isLt
    dsimp only [u, v]; rw [h3] at h1; linarith
  obtain ⟨t₀, θ₀, r₀, hmap⟩ := exists_rigid2_of_sqDist_eq u v hd
  exact ⟨t₀, θ₀, r₀, fun i hi => hmap ⟨i, hi⟩⟩

theorem isNodupNat_sound : ∀ (xs : List Nat), isNodupNat xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: r, h => by
      simp only [isNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact List.nodup_cons.mpr ⟨fun hm => by rw [List.elem_iff.mpr hm] at h; exact Bool.false_ne_true h.1.symm, isNodupNat_sound r h.2⟩

theorem isStrictlyAsc_sound : ∀ (xs : List Nat), isStrictlyAsc xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: r, h => by
      simp only [isStrictlyAsc, Bool.and_eq_true, decide_eq_true_eq] at h
      have hr := isStrictlyAsc_sound (b :: r) h.2
      rw [List.pairwise_cons] at hr ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hr⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact lt_trans h.1 (hr.1 x hx')

/-! ## 2. Word-Map (`WM`) Semantics & Carry-Free Merging -/

def wmCoeffP (wm : List (Nat × Nat × Nat)) (k : Nat) : Nat :=
  (wm.map fun e => if e.1 == k >>> 12 then laneGet e.2.1 (k &&& 4095) else 0).sum

def wmCoeffN (wm : List (Nat × Nat × Nat)) (k : Nat) : Nat :=
  (wm.map fun e => if e.1 == k >>> 12 then laneGet e.2.2 (k &&& 4095) else 0).sum

def wmCoeff (wm : List (Nat × Nat × Nat)) (k : Nat) : Int :=
  (wmCoeffP wm k : Int) - (wmCoeffN wm k : Int)

def wmSumLt (B : Nat) (wm : List (Nat × Nat × Nat)) : Prop :=
  (∀ e ∈ wm, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12)) ∧
  ∀ k, wmCoeffP wm k < B ∧ wmCoeffN wm k < B

def evalMonoW (p n m : Nat) : Int :=
  ∑ t ∈ Finset.range (2 ^ 12), if (t &&& m) == t then (laneGet p t : Int) - (laneGet n t : Int) else 0

def evalWM (wm : List (Nat × Nat × Nat)) (m : Nat) : Int :=
  (wm.map fun e => if (e.1 &&& (m >>> 12)) == e.1 then evalMonoW e.2.1 e.2.2 (m &&& 4095) else 0).sum

theorem wmCoeffP_append (xs ys : List (Nat × Nat × Nat)) (k : Nat) :
    wmCoeffP (xs ++ ys) k = wmCoeffP xs k + wmCoeffP ys k := by simp [wmCoeffP]

theorem wmCoeffN_append (xs ys : List (Nat × Nat × Nat)) (k : Nat) :
    wmCoeffN (xs ++ ys) k = wmCoeffN xs k + wmCoeffN ys k := by simp [wmCoeffN]

theorem wmCoeff_append (xs ys : List (Nat × Nat × Nat)) (k : Nat) :
    wmCoeff (xs ++ ys) k = wmCoeff xs k + wmCoeff ys k := by
  simp only [wmCoeff, wmCoeffP_append, wmCoeffN_append, Int.natCast_add]; omega

theorem evalWM_append (xs ys : List (Nat × Nat × Nat)) (m : Nat) :
    evalWM (xs ++ ys) m = evalWM xs m + evalWM ys m := by simp [evalWM]

theorem evalWM_eq_sum_range {dHi : Nat} {wm : List (Nat × Nat × Nat)}
    (hk : ∀ e ∈ wm, e.1 < 2 ^ dHi) (m : Nat) :
    evalWM wm m = ∑ hi ∈ Finset.range (2 ^ dHi),
      if (hi &&& (m >>> 12)) == hi then
        ∑ lo ∈ Finset.range (2 ^ 12), if (lo &&& (m &&& 4095)) == lo then wmCoeff wm ((hi <<< 12) ||| lo) else 0
      else 0 := by
  induction wm with
  | nil => simp [evalWM, wmCoeff, wmCoeffP, wmCoeffN]
  | cons e r ih =>
      have he : e.1 < 2 ^ dHi := hk e (List.mem_cons_self ..)
      have hr : ∀ x ∈ r, x.1 < 2 ^ dHi := fun x hx => hk x (List.mem_cons_of_mem _ hx)
      have hterm : ∀ hi ∈ Finset.range (2 ^ dHi), ∀ lo ∈ Finset.range (2 ^ 12),
          wmCoeff (e :: r) ((hi <<< 12) ||| lo) =
          (if e.1 == hi then (laneGet e.2.1 lo : Int) - (laneGet e.2.2 lo : Int) else 0) +
          wmCoeff r ((hi <<< 12) ||| lo) := fun hi _ lo hlo => by
        have hlo' : lo < 2 ^ 12 := Finset.mem_range.mp hlo
        have h1 : ((hi <<< 12) ||| lo) >>> 12 = hi := by
          apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
          have h0 : Nat.testBit lo (12 + b) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo' (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
          simp [h0]
        have h2 : ((hi <<< 12) ||| lo) &&& 4095 = lo := by
          rw [Nat.or_comm, or_shiftLeft_eq_add hlo', show (4095 : Nat) = 2 ^ 12 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo']
        simp only [wmCoeff, wmCoeffP, wmCoeffN, List.map_cons, List.sum_cons, h1, h2]
        split_ifs <;> omega
      simp only [evalWM, List.map_cons, List.sum_cons]
      rw [Finset.sum_congr rfl fun hi hhi => if_congr Iff.rfl (Finset.sum_congr rfl fun lo hlo => if_congr Iff.rfl (hterm hi hhi lo hlo) rfl) rfl]
      have hdist : ∀ hi,
          (if (hi &&& (m >>> 12)) == hi then
            ∑ lo ∈ Finset.range (2 ^ 12), if (lo &&& (m &&& 4095)) == lo then
              (if e.1 == hi then (laneGet e.2.1 lo : Int) - (laneGet e.2.2 lo : Int) else 0) + wmCoeff r ((hi <<< 12) ||| lo)
            else 0
          else 0) =
          (if hi = e.1 then (if (e.1 &&& (m >>> 12)) == e.1 then evalMonoW e.2.1 e.2.2 (m &&& 4095) else 0) else 0) +
          (if (hi &&& (m >>> 12)) == hi then
            ∑ lo ∈ Finset.range (2 ^ 12), if (lo &&& (m &&& 4095)) == lo then wmCoeff r ((hi <<< 12) ||| lo) else 0
          else 0) := fun hi => by
        by_cases heq : hi = e.1
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte, evalMonoW]
          split_ifs
          · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun lo _ => by split_ifs <;> omega
          · omega
        · have hne : (e.1 == hi) = false := beq_false_of_ne (Ne.symm heq)
          simp only [heq, hne, Bool.false_eq_true, ↓reduceIte, zero_add]
      simp_rw [hdist]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_range, he, ↓reduceIte]; exact congrArg _ (ih hr)

theorem mergeWMAux_sound : ∀ (f : Nat) (xs ys : List (Nat × Nat × Nat)),
    wmSumLt (2 ^ 64) (xs ++ ys) →
    (∀ k, wmCoeffP (mergeWMAux f xs ys) k = wmCoeffP xs k + wmCoeffP ys k ∧
          wmCoeffN (mergeWMAux f xs ys) k = wmCoeffN xs k + wmCoeffN ys k) ∧
    wmSumLt (2 ^ 64) (mergeWMAux f xs ys)
  | 0, xs, ys, h => ⟨fun k => ⟨wmCoeffP_append xs ys k, wmCoeffN_append xs ys k⟩, h⟩
  | _ + 1, [], ys, h => ⟨fun k => by simp [mergeWMAux, wmCoeffP, wmCoeffN], by simpa [mergeWMAux] using h⟩
  | _ + 1, _ :: _, [], h => ⟨fun k => by simp [mergeWMAux, wmCoeffP, wmCoeffN], by simpa [mergeWMAux] using h⟩
  | f + 1, (k1, p1, n1) :: xs, (k2, p2, n2) :: ys, h => by
      have hp1 : p1 < 2 ^ (64 * 2 ^ 12) ∧ n1 < 2 ^ (64 * 2 ^ 12) := h.1 (k1, p1, n1) (by simp)
      have hp2 : p2 < 2 ^ (64 * 2 ^ 12) ∧ n2 < 2 ^ (64 * 2 ^ 12) := h.1 (k2, p2, n2) (by simp)
      simp only [mergeWMAux]
      split_ifs with heq hlt
      · have hk : k1 = k2 := beq_iff_eq.mp heq; subst hk
        have hnc : ∀ i < 2 ^ 12, laneGet p1 i + laneGet p2 i < 2 ^ 64 ∧ laneGet n1 i + laneGet n2 i < 2 ^ 64 := fun i hi => by
          have hb := h.2 ((k1 <<< 12) ||| i)
          have hsh : ((k1 <<< 12) ||| i) >>> 12 = k1 := by
            apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
            have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 12 ≤ 12 + b)))
            simp [h0]
          have han : ((k1 <<< 12) ||| i) &&& 4095 = i := by
            rw [Nat.or_comm, or_shiftLeft_eq_add hi, show (4095 : Nat) = 2 ^ 12 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
          simp only [wmCoeffP, wmCoeffN, List.cons_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
            hsh, han, beq_self_eq_true, ↓reduceIte] at hb
          omega
        have hap := laneGet_add_no_carry (2 ^ 12) p1 p2 hp1.1 hp2.1 (fun i hi => (hnc i hi).1)
        have han := laneGet_add_no_carry (2 ^ 12) n1 n2 hp1.2 hp2.2 (fun i hi => (hnc i hi).2)
        have hsub : wmSumLt (2 ^ 64) (xs ++ ys) := ⟨fun e he => h.1 e (by rcases List.mem_append.mp he with a | b; exact List.mem_cons_of_mem _ (List.mem_append_left _ a); exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ b))), fun k => by
          have hb := h.2 k; simp only [wmCoeffP, wmCoeffN, List.cons_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append] at hb ⊢; omega⟩
        obtain ⟨ihc, ihs⟩ := mergeWMAux_sound f xs ys hsub
        have hkey : ∀ k, wmCoeffP ((k1, p1 + p2, n1 + n2) :: mergeWMAux f xs ys) k =
              wmCoeffP ((k1, p1, n1) :: xs) k + wmCoeffP ((k1, p2, n2) :: ys) k ∧
            wmCoeffN ((k1, p1 + p2, n1 + n2) :: mergeWMAux f xs ys) k =
              wmCoeffN ((k1, p1, n1) :: xs) k + wmCoeffN ((k1, p2, n2) :: ys) k := fun k => by
          have hi4 : k &&& 4095 < 2 ^ 12 := by rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
          have ic := ihc k
          simp only [wmCoeffP, wmCoeffN, List.map_cons, List.sum_cons] at ic ⊢
          rw [hap.2 _ hi4, han.2 _ hi4]; split_ifs <;> omega
        refine ⟨hkey, ⟨fun e he => by rcases List.mem_cons.mp he with rfl | he'; exact ⟨hap.1, han.1⟩; exact ihs.1 e he',
          fun k => by have := hkey k; have := h.2 k; rw [wmCoeffP_append, wmCoeffN_append] at this; omega⟩⟩
      · have hsub : wmSumLt (2 ^ 64) (xs ++ (k2, p2, n2) :: ys) := ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), fun k => by
          have hb := h.2 k; simp only [wmCoeffP, wmCoeffN, List.cons_append, List.map_cons, List.sum_cons] at hb ⊢; omega⟩
        obtain ⟨ihc, ihs⟩ := mergeWMAux_sound f xs ((k2, p2, n2) :: ys) hsub
        have hkey : ∀ k, wmCoeffP ((k1, p1, n1) :: mergeWMAux f xs ((k2, p2, n2) :: ys)) k =
              wmCoeffP ((k1, p1, n1) :: xs) k + wmCoeffP ((k2, p2, n2) :: ys) k ∧
            wmCoeffN ((k1, p1, n1) :: mergeWMAux f xs ((k2, p2, n2) :: ys)) k =
              wmCoeffN ((k1, p1, n1) :: xs) k + wmCoeffN ((k2, p2, n2) :: ys) k := fun k => by
          have ic := ihc k; simp only [wmCoeffP, wmCoeffN, List.map_cons, List.sum_cons] at ic ⊢; omega
        refine ⟨hkey, ⟨fun e he => by rcases List.mem_cons.mp he with rfl | he'; exact hp1; exact ihs.1 e he',
          fun k => by have := hkey k; have := h.2 k; rw [wmCoeffP_append, wmCoeffN_append] at this; omega⟩⟩
      · have hsub : wmSumLt (2 ^ 64) (((k1, p1, n1) :: xs) ++ ys) := ⟨fun e he => h.1 e (by rcases List.mem_cons.mp he with rfl | a; exact List.mem_cons_self ..; rcases List.mem_append.mp a with b | c; exact List.mem_cons_of_mem _ (List.mem_append_left _ b); exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ c))), fun k => by
          have hb := h.2 k; simp only [wmCoeffP, wmCoeffN, List.cons_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append] at hb ⊢; omega⟩
        obtain ⟨ihc, ihs⟩ := mergeWMAux_sound f ((k1, p1, n1) :: xs) ys hsub
        have hkey : ∀ k, wmCoeffP ((k2, p2, n2) :: mergeWMAux f ((k1, p1, n1) :: xs) ys) k =
              wmCoeffP ((k1, p1, n1) :: xs) k + wmCoeffP ((k2, p2, n2) :: ys) k ∧
            wmCoeffN ((k2, p2, n2) :: mergeWMAux f ((k1, p1, n1) :: xs) ys) k =
              wmCoeffN ((k1, p1, n1) :: xs) k + wmCoeffN ((k2, p2, n2) :: ys) k := fun k => by
          have ic := ihc k; simp only [wmCoeffP, wmCoeffN, List.map_cons, List.sum_cons] at ic ⊢; omega
        refine ⟨hkey, ⟨fun e he => by rcases List.mem_cons.mp he with rfl | he'; exact hp2; exact ihs.1 e he',
          fun k => by have := hkey k; have := h.2 k; rw [wmCoeffP_append, wmCoeffN_append] at this; omega⟩⟩

theorem wmSumLt_of_each {B : Nat} {wm : List (Nat × Nat × Nat)}
    (he : ∀ e ∈ wm, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
      ∀ i < 2 ^ 12, laneGet e.2.1 i < B ∧ laneGet e.2.2 i < B)
    (hlen : wm.length * B ≤ 2 ^ 64 ∧ 0 < 2 ^ 64) :
    wmSumLt (2 ^ 64) wm := by
  refine ⟨fun e h => ⟨(he e h).1, (he e h).2.1⟩, fun k => ?_⟩
  have hle : ∀ (xs : List (Nat × Nat × Nat)),
      (∀ e ∈ xs, ∀ i < 2 ^ 12, laneGet e.2.1 i < B ∧ laneGet e.2.2 i < B) →
      wmCoeffP xs k ≤ xs.length * B ∧ wmCoeffN xs k ≤ xs.length * B ∧
      (xs ≠ [] → wmCoeffP xs k < xs.length * B ∧ wmCoeffN xs k < xs.length * B) := by
    intro xs; induction xs with
    | nil => intro _; simp [wmCoeffP, wmCoeffN]
    | cons e r ih =>
        intro hx
        have hi4 : k &&& 4095 < 2 ^ 12 := by rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have h1 := hx e (List.mem_cons_self ..) _ hi4
        have h2 := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
        simp only [wmCoeffP, wmCoeffN, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at h2 ⊢
        refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, fun _ => ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩⟩
  have h0 := hle wm (fun e h => (he e h).2.2)
  cases wm with
  | nil => simp [wmCoeffP, wmCoeffN]
  | cons _ _ => have := h0.2.2 (by simp); omega

theorem mergeAllWM_sound (ls : List (List (Nat × Nat × Nat))) (h : wmSumLt (2 ^ 64) ls.flatten) :
    (∀ k, wmCoeffP (mergeAllWM ls) k = wmCoeffP ls.flatten k ∧
          wmCoeffN (mergeAllWM ls) k = wmCoeffN ls.flatten k) ∧
    wmSumLt (2 ^ 64) (mergeAllWM ls) := by
  have hpairs : ∀ (ms : List (List (Nat × Nat × Nat))), wmSumLt (2 ^ 64) ms.flatten →
      (∀ k, wmCoeffP (mergePairsWM ms).flatten k = wmCoeffP ms.flatten k ∧
            wmCoeffN (mergePairsWM ms).flatten k = wmCoeffN ms.flatten k) ∧
      wmSumLt (2 ^ 64) (mergePairsWM ms).flatten := by
    intro ms; induction ms using mergePairsWM.induct with
    | case1 => intro h0; exact ⟨fun _ => ⟨rfl, rfl⟩, h0⟩
    | case2 a => intro h0; exact ⟨fun _ => ⟨rfl, rfl⟩, h0⟩
    | case3 a b r ih =>
        intro h0
        simp only [List.flatten_cons] at h0
        have hab : wmSumLt (2 ^ 64) (a ++ b) := ⟨fun e he => h0.1 e (by simp only [List.mem_append] at he ⊢; rcases he with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)), fun k => by
          have := h0.2 k; simp only [wmCoeffP_append, wmCoeffN_append] at this ⊢; omega⟩
        have hr : wmSumLt (2 ^ 64) r.flatten := ⟨fun e he => h0.1 e (List.mem_append_right _ (List.mem_append_right _ he)), fun k => by
          have := h0.2 k; simp only [wmCoeffP_append, wmCoeffN_append] at this ⊢; omega⟩
        obtain ⟨hmc, hms⟩ := mergeWMAux_sound 16384 a b hab
        obtain ⟨hrc, hrs⟩ := ih hr
        have hkey : ∀ k, wmCoeffP (mergePairsWM (a :: b :: r)).flatten k = wmCoeffP (a :: b :: r).flatten k ∧
              wmCoeffN (mergePairsWM (a :: b :: r)).flatten k = wmCoeffN (a :: b :: r).flatten k := fun k => by
          simp only [mergePairsWM, List.flatten_cons, wmCoeffP_append, wmCoeffN_append, mergeWM]
          have := hmc k; have := hrc k; omega
        refine ⟨hkey, ⟨fun e he => by
          simp only [mergePairsWM, List.flatten_cons, List.mem_append, mergeWM] at he
          rcases he with h1 | h2; exact hms.1 e h1; exact hrs.1 e h2,
          fun k => by rw [(hkey k).1, (hkey k).2]; simpa [List.append_assoc] using h0.2 k⟩⟩
  have hfold : ∀ (ms : List (List (Nat × Nat × Nat))) (acc : List (Nat × Nat × Nat)),
      wmSumLt (2 ^ 64) (acc ++ ms.flatten) →
      (∀ k, wmCoeffP (ms.foldl mergeWM acc) k = wmCoeffP acc k + wmCoeffP ms.flatten k ∧
            wmCoeffN (ms.foldl mergeWM acc) k = wmCoeffN acc k + wmCoeffN ms.flatten k) ∧
      wmSumLt (2 ^ 64) (ms.foldl mergeWM acc) := by
    intro ms; induction ms with
    | nil => intro acc h0; exact ⟨fun _ => by simp [wmCoeffP, wmCoeffN], by simpa using h0⟩
    | cons a r ih =>
        intro acc h0
        simp only [List.flatten_cons] at h0
        have ha : wmSumLt (2 ^ 64) (acc ++ a) := ⟨fun e he => h0.1 e (by simp only [List.mem_append] at he ⊢; rcases he with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)), fun k => by
          have := h0.2 k; simp only [wmCoeffP_append, wmCoeffN_append] at this ⊢; omega⟩
        obtain ⟨hmc, hms⟩ := mergeWMAux_sound 16384 acc a ha
        have hnext : wmSumLt (2 ^ 64) (mergeWM acc a ++ r.flatten) := ⟨fun e he => by
          rcases List.mem_append.mp he with h1 | h2; exact hms.1 e h1; exact h0.1 e (List.mem_append_right _ (List.mem_append_right _ h2)),
          fun k => by simp only [wmCoeffP_append, wmCoeffN_append, mergeWM]; have := hmc k; have := h0.2 k; simp only [wmCoeffP_append, wmCoeffN_append] at this; omega⟩
        obtain ⟨ihc, ihs⟩ := ih (mergeWM acc a) hnext
        refine ⟨fun k => by simp only [List.foldl_cons, List.flatten_cons, wmCoeffP_append, wmCoeffN_append]; have := ihc k; have := hmc k; simp only [mergeWM] at *; omega, ihs⟩
  have haux : ∀ (f : Nat) (ms : List (List (Nat × Nat × Nat))), wmSumLt (2 ^ 64) ms.flatten →
      (∀ k, wmCoeffP (mergeAllWMAux f ms) k = wmCoeffP ms.flatten k ∧
            wmCoeffN (mergeAllWMAux f ms) k = wmCoeffN ms.flatten k) ∧
      wmSumLt (2 ^ 64) (mergeAllWMAux f ms) := by
    intro f; induction f with
    | zero =>
        intro ms h0; cases ms with
        | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, h0⟩
        | cons a r => cases r with
            | nil => exact ⟨fun _ => by simp [mergeAllWMAux, wmCoeffP, wmCoeffN], by simpa [mergeAllWMAux] using h0⟩
            | cons b r' =>
                obtain ⟨fc, fs⟩ := hfold (b :: r') a (by simpa [List.flatten_cons] using h0)
                exact ⟨fun k => by simp only [mergeAllWMAux, List.flatten_cons, wmCoeffP_append, wmCoeffN_append] at *; exact fc k, fs⟩
    | succ f ih =>
        intro ms h0; cases ms with
        | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, h0⟩
        | cons a r => cases r with
            | nil => exact ⟨fun _ => by simp [mergeAllWMAux, wmCoeffP, wmCoeffN], by simpa [mergeAllWMAux] using h0⟩
            | cons b r' =>
                obtain ⟨pc, ps⟩ := hpairs (a :: b :: r') h0
                obtain ⟨ic, is⟩ := ih (mergePairsWM (a :: b :: r')) ps
                exact ⟨fun k => ⟨(ic k).1.trans (pc k).1, (ic k).2.trans (pc k).2⟩, is⟩
  exact haux 10 ls h

theorem checkWMZero_sound : ∀ (wm : List (Nat × Nat × Nat)), checkWMZero wm = true → ∀ k, wmCoeff wm k = 0
  | [], _, k => by simp [wmCoeff, wmCoeffP, wmCoeffN]
  | (hi, p, n) :: r, h, k => by
      simp only [checkWMZero, Bool.and_eq_true, beq_iff_eq] at h
      have hr := checkWMZero_sound r h.2 k
      simp only [wmCoeff, wmCoeffP, wmCoeffN, List.map_cons, List.sum_cons, h.1.1] at hr ⊢
      split_ifs <;> omega

theorem unpackWMSparseNeg_coeff : ∀ (s : List (Nat × List (Nat × Nat))) (k : Nat),
    wmCoeff (unpackWMSparseNeg s) k = -wmCoeff (unpackWMSparse s) k
  | [], _ => by simp [unpackWMSparseNeg, unpackWMSparse, wmCoeff, wmCoeffP, wmCoeffN]
  | (hi, blks) :: r, k => by
      have ih := unpackWMSparseNeg_coeff r k
      simp only [unpackWMSparseNeg, unpackWMSparse, wmCoeff, wmCoeffP, wmCoeffN, List.map_cons, List.sum_cons] at ih ⊢
      split_ifs <;> omega

theorem wmCoeff_flatten : ∀ (ls : List (List (Nat × Nat × Nat))) (k : Nat),
    wmCoeff ls.flatten k = (ls.map fun s => wmCoeff s k).sum
  | [], _ => by simp [wmCoeff, wmCoeffP, wmCoeffN]
  | a :: r, k => by simp only [List.flatten_cons, wmCoeff_append, List.map_cons, List.sum_cons, wmCoeff_flatten r k]

/-! ## 3. Check `evalMCFromSos` & `checkBridgeShard` & `checkSwarShard12` -/

theorem evalMonoW_eq_sos12 {p n m : Nat} (hm : m < 2 ^ 12)
    (hp : p < 2 ^ (64 * 2 ^ 12) ∧ ∀ i < 2 ^ 12, laneGet p i < 2 ^ 48)
    (hn : n < 2 ^ (64 * 2 ^ 12) ∧ ∀ i < 2 ^ 12, laneGet n i < 2 ^ 48) :
    evalMonoW p n m = (laneGet (sos12W p) m : Int) - (laneGet (sos12W n) m : Int) := by
  have hsp : ∀ i < 2 ^ 12, (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet p t else 0) < 2 ^ 60 := fun i _ => by
    have hle : (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet p t else 0) ≤
        ∑ _t ∈ Finset.range (2 ^ 12), (2 ^ 48 - 1) := Finset.sum_le_sum fun t ht => by
      split_ifs; have := hp.2 t (Finset.mem_range.mp ht); omega; omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle; omega
  have hsn : ∀ i < 2 ^ 12, (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet n t else 0) < 2 ^ 60 := fun i _ => by
    have hle : (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet n t else 0) ≤
        ∑ _t ∈ Finset.range (2 ^ 12), (2 ^ 48 - 1) := Finset.sum_le_sum fun t ht => by
      split_ifs; have := hn.2 t (Finset.mem_range.mp ht); omega; omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle; omega
  rw [(sos12W_spec hp.1 hsp).2 m hm, (sos12W_spec hn.1 hsn).2 m hm]
  unfold evalMonoW; push_cast; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => by split_ifs <;> omega

theorem checkInvarBits_sound {kB aL capW : Nat} (hcap : capW < 2 ^ (64 * 2 ^ kB)) :
    checkInvarBits aL capW ((List.range kB).map fun b => (b, lowMaskPow2 kB b)) = true →
    ∀ bl < 2 ^ kB, laneGet capW bl = laneGet capW (bl &&& aL) := by
  intro hok
  have hbit : ∀ b < kB, Nat.testBit aL b = false → ∀ i < 2 ^ kB,
      Nat.testBit i b = true → laneGet capW i = laneGet capW (i - 2 ^ b) := by
    intro b hbk hnb i hi hib
    have hmem : ∀ (bs : List Nat), checkInvarBits aL capW (bs.map fun x => (x, lowMaskPow2 kB x)) = true →
        ∀ x ∈ bs, Nat.testBit aL x = false → capW = (capW &&& lowMaskPow2 kB x) + ((capW &&& lowMaskPow2 kB x) <<< (64 <<< x)) := by
      intro bs; induction bs with
      | nil => intro _ _ hx; simp at hx
      | cons y r ih =>
          intro h y' hy' hny'
          simp only [List.map_cons, checkInvarBits, Bool.and_eq_true] at h
          rcases List.mem_cons.mp hy' with rfl | hr
          · simp only [hny', Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h; exact h.1
          · exact ih h.2 y' hr hny'
    have heq := hmem (List.range kB) hok b (List.mem_range.mpr hbk) hnb
    have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
    have hbi_le : 2 ^ b ≤ i := by by_contra hlt; have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt); simp [this] at hib
    have hlo_lt : capW &&& lowMaskPow2 kB b < 2 ^ (64 * 2 ^ kB) := lt_of_le_of_lt Nat.and_le_left hcap
    have hlo_lane : ∀ j < 2 ^ kB, laneGet (capW &&& lowMaskPow2 kB b) j = if Nat.testBit j b then 0 else laneGet capW j := fun j hj => by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · rw [testBit_laneGet_eq _ j k hk, Nat.testBit_and, testBit_lowMaskPow2 hbk]
        have hlt : 64 * j + k < 64 * 2 ^ kB := by omega
        have hdiv : (64 * j + k) / 64 = j := by omega
        simp only [hlt, decide_true, Bool.true_and, hdiv]
        cases Nat.testBit j b <;> simp [testBit_laneGet_eq _ j k hk, Nat.zero_testBit]
      · have h0 := fun z => Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt z (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ k)))
        split_ifs <;> simp only [laneGet, laneMod, h0, Nat.zero_testBit]
    have hhi_lane : ∀ j < 2 ^ kB, laneGet ((capW &&& lowMaskPow2 kB b) <<< (64 <<< b)) j =
        if Nat.testBit j b then laneGet capW (j - 2 ^ b) else 0 := fun j hj => by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · rw [testBit_laneGet_eq _ j k hk, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
        by_cases hjb : Nat.testBit j b = true
        · have hjle : 2 ^ b ≤ j := by by_contra hlt; have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt); simp [this] at hjb
          have hsub : 64 * j + k - 64 * 2 ^ b = 64 * (j - 2 ^ b) + k := by omega
          have hnbj : Nat.testBit (j - 2 ^ b) b = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hjb
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, show j - 2 ^ b = j - 2 ^ b * 1 by omega, Nat.sub_mul_div]
            have := (Nat.le_div_iff_mul_le h2b).mpr (by omega : 1 * 2 ^ b ≤ j); omega
          simp only [show 64 * 2 ^ b ≤ 64 * j + k by omega, decide_true, Bool.true_and, hjb, ↓reduceIte,
            hsub, Nat.testBit_and, testBit_lowMaskPow2 hbk, show 64 * (j - 2 ^ b) + k < 64 * 2 ^ kB by omega,
            show (64 * (j - 2 ^ b) + k) / 64 = j - 2 ^ b by omega, hnbj, Bool.not_false, Bool.and_true, testBit_laneGet_eq _ (j - 2 ^ b) k hk]
        · simp only [hjb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          by_cases hge : 64 * 2 ^ b ≤ 64 * j + k
          · have hnbj : Nat.testBit (j - 2 ^ b) b = true := by
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hjb ⊢
              rw [show j - 2 ^ b = j - 2 ^ b * 1 by omega, Nat.sub_mul_div]
              have := (Nat.le_div_iff_mul_le h2b).mpr (by omega : 1 * 2 ^ b ≤ j); omega
            simp [hge, Nat.testBit_and, testBit_lowMaskPow2 hbk, show (64 * j + k - 64 * 2 ^ b) / 64 = j - 2 ^ b by omega, hnbj]
          · simp [hge]
      · have h0 := fun z => Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt z (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ k)))
        split_ifs <;> simp only [laneGet, laneMod, h0, Nat.zero_testBit]
    have hhi_lt : (capW &&& lowMaskPow2 kB b) <<< (64 <<< b) < 2 ^ (64 * 2 ^ kB) := by
      have : (capW &&& lowMaskPow2 kB b) + ((capW &&& lowMaskPow2 kB b) <<< (64 <<< b)) < 2 ^ (64 * 2 ^ kB) := by
        calc _ = capW := heq.symm
          _ < _ := hcap
      omega
    have hadd := laneGet_add_no_carry (2 ^ kB) _ _ hlo_lt hhi_lt (fun j hj => by
      rw [hlo_lane j hj, hhi_lane j hj]; split_ifs <;> simp [laneGet, laneMod, Nat.mod_lt _ (Nat.two_pow_pos 64)])
    have hi_eq := hadd.2 i hi
    rw [← heq, hlo_lane i hi, hhi_lane i hi] at hi_eq
    simp only [hib, ↓reduceIte, Nat.zero_add] at hi_eq
    exact hi_eq
  -- Clear inactive bits one by one via induction on `k ≤ kB`
  have hgen : ∀ k ≤ kB, ∀ bl < 2 ^ kB, laneGet capW bl = laneGet capW (bl &&& (aL ||| (((1 <<< kB) - 1) <<< k))) := by
    intro k; induction k with
    | zero =>
        intro _ bl hbl; congr 1; apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_zero]
        by_cases hj : j < kB
        · have : Nat.testBit ((1 <<< kB) - 1) j = true := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
            have hm : 2 ^ j * 2 ^ (kB - j) = 2 ^ kB := by rw [← Nat.pow_add]; congr 1; omega
            have hle := Nat.pow_le_pow_right (by omega : 0 < 2) hj.le
            have hp : 2 ^ kB - 1 = 2 ^ j * (2 ^ (kB - j) - 1) + (2 ^ j - 1) := by rw [Nat.mul_sub, Nat.mul_one, hm]; have := Nat.two_pow_pos j; omega
            rw [hp, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt (by have := Nat.two_pow_pos j; omega), Nat.add_zero]
            have hev : 2 ^ (kB - j) = 2 * 2 ^ (kB - 1 - j) := by rw [← Nat.pow_succ']; congr 1; omega
            rw [hev]; have := Nat.two_pow_pos (kB - 1 - j); omega
          simp [this]
        · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by omega : 0 < 2) (show kB ≤ j by omega)))
          simp [h0]
    | succ k ih =>
        intro hk bl hbl
        set x := bl &&& (aL ||| (((1 <<< kB) - 1) <<< k))
        set y := bl &&& (aL ||| (((1 <<< kB) - 1) <<< (k + 1)))
        have hx_lt : x < 2 ^ kB := lt_of_le_of_lt Nat.and_le_left hbl
        have hstep := ih (by omega) bl hbl
        rw [hstep]
        by_cases hdrop : Nat.testBit x k = true ∧ Nat.testBit aL k = false
        · have hyx : y = x - 2 ^ k := by
            apply Nat.eq_of_testBit_eq; intro j
            have hxk_le : 2 ^ k ≤ x := by by_contra hlt; have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt); simp [this] at hdrop
            have hsub : Nat.testBit (x - 2 ^ k) j = if j = k then false else Nat.testBit x j := by
              have h2k := Nat.two_pow_pos k
              have h1 := hdrop.1; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h1
              have hnb : Nat.testBit (x - 2 ^ k) k = false := by
                rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, show x - 2 ^ k = x - 2 ^ k * 1 by omega, Nat.sub_mul_div]
                have := (Nat.le_div_iff_mul_le h2k).mpr (by omega : 1 * 2 ^ k ≤ x); omega
              by_cases hjk : j = k
              · subst hjk; simpa using hnb
              · simp only [hjk, ↓reduceIte]
                have := congrArg (fun z => Nat.testBit z j) (Nat.sub_add_cancel hxk_le)
                rw [Nat.add_comm] at this
                -- use bit parity via testBit_or
                have hor : (x - 2 ^ k) + 2 ^ k = (x - 2 ^ k) ||| (1 <<< k) := by
                  apply Nat.eq_of_testBit_eq; intro c
                  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.testBit_eq_decide_div_mod_eq]
                  by_cases hc : c < k
                  · have hp : 2 ^ k = 2 ^ c * (2 * 2 ^ (k - c - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                    rw [hp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos c), Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]; simp [show ¬ k = c by omega]
                  · by_cases hce : c = k
                    · subst hce; rw [show (x - 2 ^ c) + 2 ^ c = (x - 2 ^ c) + 2 ^ c * 1 by omega, Nat.add_mul_div_left _ _ h2k]
                      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hnb; simp [show ((x - 2 ^ c) / 2 ^ c + 1) % 2 = 1 by omega]
                    · have hp : 2 ^ c = 2 ^ k * 2 ^ (c - k) := by rw [← Nat.pow_add]; congr 1; omega
                      have hp2 : 2 ^ (c - k) = 2 * 2 ^ (c - k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
                      rw [hp, ← Nat.div_div_eq_div_mul, show (x - 2 ^ k) + 2 ^ k = (x - 2 ^ k) + 2 ^ k * 1 by omega,
                        Nat.add_mul_div_left _ _ h2k, hp2, ← Nat.div_div_eq_div_mul]
                      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hnb
                      rw [show ((x - 2 ^ k) / 2 ^ k + 1) / 2 = ((x - 2 ^ k) / 2 ^ k) / 2 by omega]
                      simp [show ¬ k = c by omega, Nat.testBit_eq_decide_div_mod_eq, hp, hp2, ← Nat.div_div_eq_div_mul]
                have h2 := congrArg (fun z => Nat.testBit z j) hor
                rw [Nat.sub_add_cancel hxk_le, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_false (show ¬ k = j by omega), Bool.or_false] at h2
                exact h2.symm
            rw [hsub]
            dsimp only [x, y]; simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hjk : j = k
            · subst hjk; simp [hdrop.2]
            · simp only [hjk, ↓reduceIte]
              by_cases hlt : j < k
              · simp [show ¬ k ≤ j by omega, show ¬ k + 1 ≤ j by omega]
              · by_cases hjkB : j < kB
                · have ht1 : ∀ m < kB, Nat.testBit ((1 <<< kB) - 1) m = true := fun m hm => by
                    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
                    have hmul : 2 ^ m * 2 ^ (kB - m) = 2 ^ kB := by rw [← Nat.pow_add]; congr 1; omega
                    have hle := Nat.pow_le_pow_right (by omega : 0 < 2) hm.le
                    have hp : 2 ^ kB - 1 = 2 ^ m * (2 ^ (kB - m) - 1) + (2 ^ m - 1) := by rw [Nat.mul_sub, Nat.mul_one, hmul]; have := Nat.two_pow_pos m; omega
                    rw [hp, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt (by have := Nat.two_pow_pos m; omega), Nat.add_zero]
                    have hev : 2 ^ (kB - m) = 2 * 2 ^ (kB - 1 - m) := by rw [← Nat.pow_succ']; congr 1; omega
                    rw [hev]; have := Nat.two_pow_pos (kB - 1 - m); omega
                  simp [show k ≤ j by omega, show k + 1 ≤ j by omega, ht1 (j - k) (by omega), ht1 (j - (k + 1)) (by omega)]
                · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by omega : 0 < 2) (show kB ≤ j by omega)))
                  simp [h0]
          rw [hyx]; exact hbit k (by omega) hdrop.2 x hx_lt hdrop.1
        · congr 1; apply Nat.eq_of_testBit_eq; intro j
          by_cases hjk : j = k
          · subst hjk; dsimp only [x, y] at hdrop ⊢
            simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft] at hdrop ⊢
            cases hblj : bl.testBit j <;> cases halj : aL.testBit j <;> simp_all
          · dsimp only [x, y]; simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hlt : j < k
            · simp [show ¬ k ≤ j by omega, show ¬ k + 1 ≤ j by omega]
            · by_cases hjkB : j < kB
              · have ht1 : ∀ m < kB, Nat.testBit ((1 <<< kB) - 1) m = true := fun m hm => by
                  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
                  have hmul : 2 ^ m * 2 ^ (kB - m) = 2 ^ kB := by rw [← Nat.pow_add]; congr 1; omega
                  have hle := Nat.pow_le_pow_right (by omega : 0 < 2) hm.le
                  have hp : 2 ^ kB - 1 = 2 ^ m * (2 ^ (kB - m) - 1) + (2 ^ m - 1) := by rw [Nat.mul_sub, Nat.mul_one, hmul]; have := Nat.two_pow_pos m; omega
                  rw [hp, Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt (by have := Nat.two_pow_pos m; omega), Nat.add_zero]
                  have hev : 2 ^ (kB - m) = 2 * 2 ^ (kB - 1 - m) := by rw [← Nat.pow_succ']; congr 1; omega
                  rw [hev]; have := Nat.two_pow_pos (kB - 1 - m); omega
                simp [show k ≤ j by omega, show k + 1 ≤ j by omega, ht1 (j - k) (by omega), ht1 (j - (k + 1)) (by omega)]
              · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by omega : 0 < 2) (show kB ≤ j by omega)))
                simp [h0]
  intro bl hbl; rw [hgen kB le_rfl bl hbl]; congr 1; apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj : j < kB
  · simp [show ¬ kB ≤ j by omega]
  · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by omega : 0 < 2) (show kB ≤ j by omega))); simp [h0]

theorem checkBridgeRange_sound (cTris : List Nat) (chkOne : Nat → Bool) :
    ∀ (cnt lo mc : Nat), checkBridgeRange cTris chkOne lo cnt = true →
      lo ≤ mc → mc < lo + cnt → noTri cTris mc = true → chkOne mc = true
  | 0, _, _, _, h1, h2, _ => by omega
  | cnt + 1, lo, mc, hok, h1, h2, hnt => by
      simp only [checkBridgeRange, Bool.and_eq_true] at hok
      by_cases heq : mc = lo
      · subst heq; simpa [hnt] using hok.1
      · exact checkBridgeRange_sound cTris chkOne cnt (lo + 1) mc hok.2 (by omega) (by omega) hnt

end C100a
