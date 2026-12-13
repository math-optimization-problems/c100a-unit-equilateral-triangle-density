module

public import C100a.E2Avg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open MeasureTheory Real Set Finset
open scoped Classical

def AvoidsUnitTri2 (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, sqDist2 p q = 1 → sqDist2 q r = 1 → sqDist2 p r ≠ 1

lemma bit_listMaskAux : ∀ (xs seen : List Nat) (i : Nat),
    (∀ x ∈ xs, x < 19) → (∀ s ∈ seen, s < 19) → i < 19 →
    listMaskAux xs seen < 524288 ∧
    ((listMaskAux xs seen / 2 ^ i) % 2 = 1 ↔ i ∈ xs ∧ i ∉ seen)
  | [], _, i, _, _, _ => by simp [listMaskAux]
  | x :: rest, seen, i, hxs, hseen, hi => by
      have hx : x < 19 := hxs x (List.mem_cons_self ..)
      have hrest : ∀ y ∈ rest, y < 19 := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      unfold listMaskAux
      by_cases hmem : seen.elem x = true
      · simp only [hmem, ↓reduceIte]
        have hxseen : x ∈ seen := List.elem_iff.mp hmem
        have ih := bit_listMaskAux rest seen i hrest hseen hi
        refine ⟨ih.1, ?_⟩
        rw [ih.2]; constructor
        · rintro ⟨hr, hns⟩; exact ⟨List.mem_cons_of_mem _ hr, hns⟩
        · rintro ⟨hc, hns⟩
          rcases List.mem_cons.mp hc with rfl | hr
          · exact absurd hxseen hns
          · exact ⟨hr, hns⟩
      · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
        have hxnseen : x ∉ seen := fun h => hmem (List.elem_iff.mpr h)
        have hseen' : ∀ s ∈ x :: seen, s < 19 := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hs'; exact hx; exact hseen s hs'
        have ih_all : ∀ j < 19, ((listMaskAux rest (x :: seen) / 2 ^ j) % 2 = 1 ↔ j ∈ rest ∧ j ∉ x :: seen) :=
          fun j hj => (bit_listMaskAux rest (x :: seen) j hrest hseen' hj).2
        have hlt_rest := (bit_listMaskAux rest (x :: seen) i hrest hseen' hi).1
        have hbx0 : (listMaskAux rest (x :: seen) / 2 ^ x) % 2 = 0 := by
          have h1 := ih_all x hx
          have hnot : ¬ (x ∈ rest ∧ x ∉ x :: seen) := fun h => h.2 (List.mem_cons_self ..)
          have hne : (listMaskAux rest (x :: seen) / 2 ^ x) % 2 ≠ 1 := fun hc => hnot (h1.mp hc)
          omega
        have hbit_sum : ∀ (m : Nat), m < 524288 →
            m = ∑ j ∈ Finset.range 19, if (m / 2 ^ j) % 2 = 1 then 2 ^ j else 0 := by
          intro m hm
          have hgen : ∀ (k n : Nat), n < 2 ^ k →
              n = ∑ j ∈ Finset.range k, if (n / 2 ^ j) % 2 = 1 then 2 ^ j else 0 := by
            intro k; induction k with
            | zero => intro n hn; simp; omega
            | succ k ihk =>
                intro n hn
                rw [Finset.sum_range_succ]
                have hpk : 0 < 2 ^ k := Nat.pow_pos (by omega)
                have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
                by_cases hnl : n < 2 ^ k
                · have hdiv0 : (n / 2 ^ k) % 2 = 0 := by rw [Nat.div_eq_of_lt hnl]
                  simp only [hdiv0, zero_ne_one, ↓reduceIte, add_zero]
                  exact ihk n hnl
                · have hsub : n - 2 ^ k < 2 ^ k := by omega
                  have hdiv1 : (n / 2 ^ k) % 2 = 1 := by
                    have hq : n / 2 ^ k = 1 :=
                      Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpk).mpr (by omega)))
                        ((Nat.le_div_iff_mul_le hpk).mpr (by omega))
                    rw [hq]
                  simp only [hdiv1, ↓reduceIte]
                  have hrec := ihk (n - 2 ^ k) hsub
                  have hsame : ∑ j ∈ Finset.range k, (if ((n - 2 ^ k) / 2 ^ j) % 2 = 1 then 2 ^ j else 0) =
                      ∑ j ∈ Finset.range k, (if (n / 2 ^ j) % 2 = 1 then 2 ^ j else 0) := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    have hjk : j < k := Finset.mem_range.mp hj
                    have h2k : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
                      have h1 : k = j + 1 + (k - j - 1) := by omega
                      conv_lhs => rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
                      exact Nat.mul_assoc _ _ _
                    have hne : n = (n - 2 ^ k) + 2 ^ j * (2 * 2 ^ (k - j - 1)) := by omega
                    conv_rhs => rw [hne, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]
                  rw [← hsame]; omega
          exact hgen 19 m (by simpa using hm)
        set r := listMaskAux rest (x :: seen)
        have hsum_add : 2 ^ x + r =
            ∑ j ∈ Finset.range 19, if (j = x ∨ (r / 2 ^ j) % 2 = 1) then 2 ^ j else 0 := by
          have hr_eq := hbit_sum r hlt_rest
          have hx_mem : x ∈ Finset.range 19 := Finset.mem_range.mpr hx
          have hL1 := Finset.add_sum_erase (Finset.range 19) (fun j => if (r / 2 ^ j) % 2 = 1 then 2 ^ j else 0) hx_mem
          have hR1 := Finset.add_sum_erase (Finset.range 19) (fun j => if j = x ∨ (r / 2 ^ j) % 2 = 1 then 2 ^ j else 0) hx_mem
          conv_lhs => rw [hr_eq, ← hL1]
          conv_rhs => rw [← hR1]
          simp only [hbx0, zero_ne_one, ↓reduceIte, true_or, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ x := (Finset.mem_erase.mp hj).1
          simp [hne]
        have hlt_new : 2 ^ x + r < 524288 := by
          rw [hsum_add]
          have hle : (∑ j ∈ Finset.range 19, if j = x ∨ (r / 2 ^ j) % 2 = 1 then 2 ^ j else 0) ≤
              ∑ j ∈ Finset.range 19, 2 ^ j :=
            Finset.sum_le_sum fun j _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
          have h17 : ∑ j ∈ Finset.range 19, 2 ^ j = 524287 := by decide
          omega
        refine ⟨hlt_new, ?_⟩
        rw [hsum_add, testBit_sum_pow2 (fun j => j = x ∨ (r / 2 ^ j) % 2 = 1) 19 i hi]
        by_cases hix : i = x
        · subst hix; simp [hxnseen]
        · simp only [hix, false_or]
          have h1 := ih_all i hi
          by_cases hri : (r / 2 ^ i) % 2 = 1
          · simp only [hri, ↓reduceIte, true_iff]
            have h2 := h1.mp hri
            exact ⟨List.mem_cons_of_mem _ h2.1, fun h => h2.2 (List.mem_cons_of_mem _ h)⟩
          · simp only [hri, ↓reduceIte, zero_ne_one, false_iff]
            rintro ⟨hc, hns⟩
            rcases List.mem_cons.mp hc with rfl | hr
            · exact hix rfl
            · exact hri (h1.mpr ⟨hr, fun hs => by rcases List.mem_cons.mp hs with rfl | hs'; exact hix rfl; exact hns hs'⟩)

lemma isSubmask_maskOf_listMask (S' : Set (ℝ × ℝ)) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool)
    {L : List Nat} (hL : ∀ i ∈ L, i < 19) :
    isSubmask 19 (maskOf S' t θ refl) (listMask L) = true ↔
      ∀ i ∈ L, rigid2 t θ refl (moserVert i) ∈ S' := by
  have hmlt : maskOf S' t θ refl < 2 ^ 19 := by simpa using maskOf_lt S' t θ refl
  have hllt : listMask L < 2 ^ 19 := by
    simpa [listMask] using (bit_listMaskAux L [] 0 hL (by simp) (by omega)).1
  rw [isSubmask_iff_bits 19 _ _ hmlt hllt]
  constructor
  · intro hall i hi
    have hi17 : i < 19 := hL i hi
    have hbit_l : (listMask L / 2 ^ i) % 2 = 1 :=
      (bit_listMaskAux L [] i hL (by simp) hi17).2.mpr ⟨hi, by simp⟩
    have hbit_m := hall i hi17 hbit_l
    unfold maskOf at hbit_m
    rw [testBit_sum_pow2 (fun j => rigid2 t θ refl (moserVert j) ∈ S') 19 i hi17] at hbit_m
    by_contra hnot; simp [hnot] at hbit_m
  · intro hall i hi17 hbit_l
    have hi : i ∈ L := ((bit_listMaskAux L [] i hL (by simp) hi17).2.mp hbit_l).1
    unfold maskOf
    rw [testBit_sum_pow2 (fun j => rigid2 t θ refl (moserVert j) ∈ S') 19 i hi17]
    simp [hall i hi]

lemma maskOf_no_unitTri {S' : Set (ℝ × ℝ)} (hfree : AvoidsUnitTri2 S')
    (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    ∀ tm ∈ unitTriMasks, isSubmask 19 (maskOf S' t θ refl) tm = false := by
  intro tm htm
  unfold unitTriMasks at htm
  rcases List.mem_map.mp htm with ⟨⟨a, b, c⟩, hmem, rfl⟩
  have hok := of_decide_eq_true ((List.all_eq_true.mp unitTris_equilateral_ok) (a, b, c) hmem)
  rcases hok with ⟨ha, hb, hc, hab, hac, hbc⟩
  have hne_ab : a ≠ b := by
    intro heq; subst heq
    have h0 : pqSqDist (coordsMoser.getD a (0, 0, 0, 0)) (coordsMoser.getD a (0, 0, 0, 0)) = (0, 0) := by
      unfold pqSqDist; simp
    rw [h0] at hab; cases hab
  have hne_ac : a ≠ c := by
    intro heq; subst heq
    have h0 : pqSqDist (coordsMoser.getD a (0, 0, 0, 0)) (coordsMoser.getD a (0, 0, 0, 0)) = (0, 0) := by
      unfold pqSqDist; simp
    rw [h0] at hac; cases hac
  have hne_bc : b ≠ c := by
    intro heq; subst heq
    have h0 : pqSqDist (coordsMoser.getD b (0, 0, 0, 0)) (coordsMoser.getD b (0, 0, 0, 0)) = (0, 0) := by
      unfold pqSqDist; simp
    rw [h0] at hbc; cases hbc
  have hmask_eq : 2 ^ a + 2 ^ b + 2 ^ c = listMask [a, b, c] := by
    have h1 : ([a].elem b) = false := by
      cases he : [a].elem b
      · rfl
      · exfalso; have := List.elem_iff.mp he; simp [Ne.symm hne_ab] at this
    have h2 : ([b, a].elem c) = false := by
      cases he : [b, a].elem c
      · rfl
      · exfalso; have := List.elem_iff.mp he; simp [Ne.symm hne_ac, Ne.symm hne_bc] at this
    have hstep : listMask [a, b, c] = 2 ^ a + (2 ^ b + (2 ^ c + 0)) := by
      rw [listMask, listMaskAux, List.elem_nil]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [listMaskAux, h1]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [listMaskAux, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [listMaskAux]
    omega
  rw [hmask_eq]
  cases hsub : isSubmask 19 (maskOf S' t θ refl) (listMask [a, b, c])
  · rfl
  · exfalso
    have hall := (isSubmask_maskOf_listMask S' t θ refl (L := [a, b, c]) (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)).mp hsub
    have hpa : rigid2 t θ refl (moserVert a) ∈ S' := hall a (by simp)
    have hpb : rigid2 t θ refl (moserVert b) ∈ S' := hall b (by simp)
    have hpc : rigid2 t θ refl (moserVert c) ∈ S' := hall c (by simp)
    have hd : ∀ u v : Nat, pqSqDist (coordsMoser.getD u (0, 0, 0, 0)) (coordsMoser.getD v (0, 0, 0, 0)) = (12, 0) →
        sqDist2 (rigid2 t θ refl (moserVert u)) (rigid2 t θ refl (moserVert v)) = 1 := fun u v hpq => by
      rw [sqDist2_rigid2]
      unfold moserVert
      have h1 := moserPt_sqDist (coordsMoser.getD u (0, 0, 0, 0)) (coordsMoser.getD v (0, 0, 0, 0))
      rw [hpq] at h1
      simp only [Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at h1
      linarith
    exact hfree _ hpa _ hpb _ hpc (hd a b hab) (hd b c hbc) (hd a c hac)

theorem e2Avg_comb_bound {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R) (hfree : AvoidsUnitTri2 S') :
    (vInt.sum : ℝ) * (volume S').toReal +
    (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 (ind2 S') (pqRadius pq)) pairClassesPQ cInInt).sum ≤
      (bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal := by
  let scoreFn : (ℝ × ℝ) → ℝ → Bool → ℝ := fun t θ refl =>
    (evalTerms 19 rawTermList (maskOf S' t θ refl) : ℝ)
  have hterm_single : ∀ (i : Nat), i < 19 → ∀ t θ refl,
      ((if isSubmask 19 (maskOf S' t θ refl) (2 ^ i) then vInt.getD i 0 else 0 : Int) : ℝ) =
      (vInt.getD i 0 : ℝ) * patInd S' [moserVert i] t θ refl := by
    intro i hi t θ refl
    have hlm : 2 ^ i = listMask [i] := by simp [listMask, listMaskAux]
    rw [hlm]; unfold patInd
    by_cases h : isSubmask 19 (maskOf S' t θ refl) (listMask [i]) = true
    · have hm := (isSubmask_maskOf_listMask S' t θ refl (L := [i]) (by simp [hi])).mp h
      simp [h, hm i (by simp)]
    · have hm : ¬ (rigid2 t θ refl (moserVert i) ∈ S') := fun hc =>
        h ((isSubmask_maskOf_listMask S' t θ refl (L := [i]) (by simp [hi])).mpr (by simp [hc]))
      simp [h, hm]
  have hterm_pair : ∀ p ∈ pairWeights, ∀ t θ refl,
      ((if isSubmask 19 (maskOf S' t θ refl) (2 ^ p.1 + 2 ^ p.2.1) then p.2.2.2 else 0 : Int) : ℝ) =
      (p.2.2.2 : ℝ) * patInd S' [moserVert p.1, moserVert p.2.1] t θ refl := by
    intro p hp t θ refl
    have hok := of_decide_eq_true ((List.all_eq_true.mp pairWeights_class_ok) p hp)
    have hne : p.1 ≠ p.2.1 := by omega
    have hlm : 2 ^ p.1 + 2 ^ p.2.1 = listMask [p.1, p.2.1] := by
      have h1 : ([p.1].elem p.2.1) = false := by
        cases he : [p.1].elem p.2.1
        · rfl
        · exfalso; have := List.elem_iff.mp he; simp [Ne.symm hne] at this
      have hstep : listMask [p.1, p.2.1] = 2 ^ p.1 + (2 ^ p.2.1 + 0) := by
        rw [listMask, listMaskAux, List.elem_nil]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [listMaskAux, h1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [listMaskAux]
      omega
    rw [hlm]; unfold patInd
    have hL : ∀ i ∈ [p.1, p.2.1], i < 19 := by
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> omega
    by_cases h : isSubmask 19 (maskOf S' t θ refl) (listMask [p.1, p.2.1]) = true
    · have hm := (isSubmask_maskOf_listMask S' t θ refl hL).mp h
      simp [h, hm p.1 (by simp), hm p.2.1 (by simp)]
    · have hm : ¬ (rigid2 t θ refl (moserVert p.1) ∈ S' ∧ rigid2 t θ refl (moserVert p.2.1) ∈ S') := by
        rintro ⟨h1, h2⟩
        exact h ((isSubmask_maskOf_listMask S' t θ refl hL).mpr (by
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl; exact h1; exact h2))
      simp [h, hm]
  have hterm_cong : ∀ c ∈ allCongs, ∀ t θ refl,
      ((if isSubmask 19 (maskOf S' t θ refl) c.2.2.2.1 then c.2.2.2.2.2 else 0 : Int) : ℝ) +
      ((if isSubmask 19 (maskOf S' t θ refl) c.2.2.2.2.1 then -c.2.2.2.2.2 else 0 : Int) : ℝ) =
      (c.2.2.2.2.2 : ℝ) * patInd S' ((unpackVerts c.1 c.2.1).map moserVert) t θ refl +
      (-c.2.2.2.2.2 : ℝ) * patInd S' ((unpackVerts c.1 c.2.2.1).map moserVert) t θ refl := by
    intro c hc t θ refl
    have hs := checkOneCong_spec c (allCongs_ok c hc)
    have hU : ∀ i ∈ unpackVerts c.1 c.2.1, i < 19 := hs.2.1
    have hV : ∀ i ∈ unpackVerts c.1 c.2.2.1, i < 19 := hs.2.2.1
    have hpat : ∀ (L : List Nat), (∀ i ∈ L, i < 19) → ∀ (w : Int),
        ((if isSubmask 19 (maskOf S' t θ refl) (listMask L) then w else 0 : Int) : ℝ) =
        (w : ℝ) * patInd S' (L.map moserVert) t θ refl := fun L hL w => by
      unfold patInd
      by_cases h : isSubmask 19 (maskOf S' t θ refl) (listMask L) = true
      · have hm := (isSubmask_maskOf_listMask S' t θ refl hL).mp h
        have hall : ∀ p ∈ L.map moserVert, rigid2 t θ refl p ∈ S' := by
          intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩; exact hm i hi
        have hpat1 : (if ∀ p ∈ L.map moserVert, rigid2 t θ refl p ∈ S' then (1 : ℝ) else 0) = 1 := by
          split_ifs; rfl
        rw [hpat1]; simp only [h, ↓reduceIte, mul_one]
      · have hnot : ¬ (∀ p ∈ L.map moserVert, rigid2 t θ refl p ∈ S') := fun hall =>
          h ((isSubmask_maskOf_listMask S' t θ refl hL).mpr (fun i hi => hall _ (List.mem_map_of_mem hi)))
        have hpat0 : (if ∀ p ∈ L.map moserVert, rigid2 t θ refl p ∈ S' then (1 : ℝ) else 0) = 0 := by
          split_ifs; rfl
        rw [hpat0]
        split_ifs; simp
    rw [hs.2.2.2.1, hs.2.2.2.2.1, hpat _ hU c.2.2.2.2.2, hpat _ hV (-c.2.2.2.2.2)]
    push_cast; rfl
  have hpt_le : ∀ t θ refl,
      scoreFn t θ refl ≤ (disk2 x₀ (R + 5)).indicator (fun _ => (bInt : ℝ)) t := by
    intro t θ refl
    by_cases ht : t ∈ disk2 x₀ (R + 5)
    · rw [Set.indicator_of_mem ht]
      dsimp only [scoreFn]
      exact Int.cast_le.mpr (comb_master_bound (maskOf S' t θ refl) (maskOf_lt S' t θ refl)
        (maskOf_no_unitTri hfree t θ refl))
    · rw [Set.indicator_of_notMem ht]
      have hmask0 : maskOf S' t θ refl = 0 := by
        unfold maskOf
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi17 : i < 19 := Finset.mem_range.mp hi
        have hnot : rigid2 t θ refl (moserVert i) ∉ S' := fun hmem => by
          have hd : rigid2 t θ refl (moserVert i) ∈ disk2 x₀ R := hSsub hmem
          have hq : sqDist2 (ortho2 θ refl (moserVert i)) (0, 0) ≤ 25 := by
            rw [sqDist2_ortho2]; exact moserVert_sqDist_le_25 i hi17
          exact ht (sqDist2_of_add_lt hR hd hq)
        simp [hnot]
      have hall_pos : ∀ p ∈ rawTermList, 0 < p.1 := rawTermList_pos
      have heval0 : evalTerms 19 rawTermList 0 = 0 := by
        unfold evalTerms
        have hzero : ∀ L : List (Nat × Int), (∀ p ∈ L, 0 < p.1 ∧ p.1 < 524288) →
            (L.map fun p => if isSubmask 19 0 p.1 then p.2 else 0).sum = 0 := by
          intro L hL; induction L with
          | nil => rfl
          | cons p rest ih =>
              simp only [List.map_cons, List.sum_cons]
              have hp := hL p (List.mem_cons_self ..)
              have hsub0 : isSubmask 19 0 p.1 = false := by
                cases hs : isSubmask 19 0 p.1
                · rfl
                · exfalso
                  have hbits := (isSubmask_iff_bits 19 0 p.1 (by decide) (by simpa using hp.2)).mp hs
                  have hpos := hp.1
                  have hex : ∃ i < 19, (p.1 / 2 ^ i) % 2 = 1 := by
                    by_contra hno; push Not at hno
                    have hsum := (bit_listMaskAux [] [] 0 (by simp) (by simp) (by omega)).1
                    have h0gen : ∀ (k n : Nat), n < 2 ^ k → (∀ i < k, (n / 2 ^ i) % 2 ≠ 1) → n = 0 := by
                      intro k; induction k with
                      | zero => intro n hn _; omega
                      | succ k ihk =>
                          intro n hn hall
                          have hpk : 0 < 2 ^ k := Nat.pow_pos (by omega)
                          have hnl : n < 2 ^ k := by
                            by_contra hge
                            have hq : n / 2 ^ k = 1 :=
                              Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpk).mpr (by rw [Nat.pow_succ] at hn; omega)))
                                ((Nat.le_div_iff_mul_le hpk).mpr (by omega))
                            exact hall k (by omega) (by rw [hq])
                          exact ihk n hnl (fun i hi => hall i (by omega))
                    have := h0gen 19 p.1 (by simpa using hp.2) hno
                    omega
                  rcases hex with ⟨i, hi, hbi⟩
                  have h0 := hbits i hi hbi
                  simp at h0
              rw [hsub0]; simp [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
        exact hzero rawTermList (fun p hp => ⟨hall_pos p hp, rawTermList_lt_max p hp⟩)
      dsimp only [scoreFn]; rw [hmask0, heval0]; norm_num
  let vItems : List (ℝ × List (ℝ × ℝ)) := (List.range 19).map fun i => ((vInt.getD i 0 : ℝ), [moserVert i])
  let pItems : List (ℝ × List (ℝ × ℝ)) := pairWeights.map fun p => ((p.2.2.2 : ℝ), [moserVert p.1, moserVert p.2.1])
  let cItems : List (ℝ × List (ℝ × ℝ)) := allCongs.flatMap fun c =>
    [((c.2.2.2.2.2 : ℝ), (unpackVerts c.1 c.2.1).map moserVert),
     ((-c.2.2.2.2.2 : ℝ), (unpackVerts c.1 c.2.2.1).map moserVert)]
  let allItems := vItems ++ pItems ++ cItems
  have hscore_eq : ∀ t θ refl,
      scoreFn t θ refl = (allItems.map fun it => it.1 * patInd S' it.2 t θ refl).sum := by
    intro t θ refl
    dsimp only [scoreFn]
    unfold evalTerms rawTermList
    simp only [List.map_append, List.sum_append, Int.cast_add, allItems]
    have hv_eq : ((vertTerms.map fun p => (if isSubmask 19 (maskOf S' t θ refl) p.1 then p.2 else 0 : Int)).sum : ℝ) =
        (vItems.map fun it => it.1 * patInd S' it.2 t θ refl).sum := by
      have hlist : ∀ L : List Nat, (∀ i ∈ L, i < 19) →
          (((L.map (fun i => (2 ^ i, vInt.getD i 0))).map fun p =>
              (if isSubmask 19 (maskOf S' t θ refl) p.1 then p.2 else 0 : Int)).sum : ℝ) =
          (((L.map fun i => ((vInt.getD i 0 : ℝ), [moserVert i])).map fun it =>
              it.1 * patInd S' it.2 t θ refl).sum) := by
        intro L hL; induction L with
        | nil => simp
        | cons i r ih =>
            simp only [List.map_cons, List.sum_cons, Int.cast_add]
            rw [hterm_single i (hL i (List.mem_cons_self ..)) t θ refl,
              ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))]
      exact hlist (List.range 19) (fun i hi => List.mem_range.mp hi)
    have hp_eq : ((pairTermList.map fun p => (if isSubmask 19 (maskOf S' t θ refl) p.1 then p.2 else 0 : Int)).sum : ℝ) =
        (pItems.map fun it => it.1 * patInd S' it.2 t θ refl).sum := by
      have hlist : ∀ L : List (Nat × Nat × Nat × Int), (∀ p ∈ L, p ∈ pairWeights) →
          (((L.map (fun p => (2 ^ p.1 + 2 ^ p.2.1, p.2.2.2))).map fun p =>
              (if isSubmask 19 (maskOf S' t θ refl) p.1 then p.2 else 0 : Int)).sum : ℝ) =
          (((L.map fun p => ((p.2.2.2 : ℝ), [moserVert p.1, moserVert p.2.1])).map fun it =>
              it.1 * patInd S' it.2 t θ refl).sum) := by
        intro L hL; induction L with
        | nil => simp
        | cons p r ih =>
            simp only [List.map_cons, List.sum_cons, Int.cast_add]
            rw [hterm_pair p (hL p (List.mem_cons_self ..)) t θ refl,
              ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
      exact hlist pairWeights (fun _ h => h)
    have hc_eq : (((congTermsOf allCongs).map fun p => (if isSubmask 19 (maskOf S' t θ refl) p.1 then p.2 else 0 : Int)).sum : ℝ) =
        (cItems.map fun it => it.1 * patInd S' it.2 t θ refl).sum := by
      have hlist : ∀ L : List CongRec, (∀ c ∈ L, c ∈ allCongs) →
          (((L.flatMap fun c => [(c.2.2.2.1, c.2.2.2.2.2),
            (c.2.2.2.2.1, -c.2.2.2.2.2)]).map fun p =>
              (if isSubmask 19 (maskOf S' t θ refl) p.1 then p.2 else 0 : Int)).sum : ℝ) =
          ((L.flatMap fun c => [((c.2.2.2.2.2 : ℝ), (unpackVerts c.1 c.2.1).map moserVert),
            ((-c.2.2.2.2.2 : ℝ), (unpackVerts c.1 c.2.2.1).map moserVert)]).map fun it =>
              it.1 * patInd S' it.2 t θ refl).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons c r ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
              List.map_nil, List.sum_nil, add_zero, Int.cast_add]
            rw [hterm_cong c (hL c (List.mem_cons_self ..)) t θ refl,
              ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
      exact hlist allCongs (fun _ h => h)
    rw [hv_eq, hp_eq, hc_eq]
  have hall_items_ok : ∀ it ∈ allItems, it.2 ≠ [] ∧ ∀ p ∈ it.2, sqDist2 p (0, 0) ≤ 25 := by
    intro it hit
    dsimp only [allItems] at hit
    rcases List.mem_append.mp hit with hvp | hc
    · rcases List.mem_append.mp hvp with hv | hp
      · rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
        exact ⟨by simp, fun p hp => by simp at hp; subst hp; exact moserVert_sqDist_le_25 i (List.mem_range.mp hi)⟩
      · rcases List.mem_map.mp hp with ⟨p, hp_mem, rfl⟩
        have hok := of_decide_eq_true ((List.all_eq_true.mp pairWeights_class_ok) p hp_mem)
        refine ⟨by simp, fun q hq => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact moserVert_sqDist_le_25 p.1 hok.1
        · exact moserVert_sqDist_le_25 p.2.1 hok.2.1
    · rcases List.mem_flatMap.mp hc with ⟨c, hcm, hitc⟩
      have hs := checkOneCong_spec c (allCongs_ok c hcm)
      have hpos_k : 0 < c.1 := hs.1
      have hne_unpack : ∀ n code, 0 < n → unpackVerts n code ≠ [] := fun n code hn => by
        cases n with | zero => omega | succ _ => simp [unpackVerts]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hitc
      rcases hitc with rfl | rfl
      · refine ⟨by simp [hne_unpack c.1 c.2.1 hpos_k], fun p hp => ?_⟩
        rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        exact moserVert_sqDist_le_25 i (hs.2.1 i hi)
      · refine ⟨by simp [hne_unpack c.1 c.2.2.1 hpos_k], fun p hp => ?_⟩
        rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
        exact moserVert_sqDist_le_25 i (hs.2.2.1 i hi)
  have hrhs_int : Integrable (fun t : ℝ × ℝ => (disk2 x₀ (R + 5)).indicator (fun _ => (bInt : ℝ)) t) volume :=
    (integrable_indicator_iff (measurableSet_disk2 x₀ (R + 5))).mpr
      (integrableOn_const (hs := (volume_disk2_lt_top x₀ (by linarith)).ne))
  have hint_list_t : ∀ (M : List (ℝ × List (ℝ × ℝ))), (∀ it ∈ M, it.2 ≠ [] ∧ ∀ p ∈ it.2, sqDist2 p (0, 0) ≤ 25) →
      ∀ θ refl, Integrable (fun t : ℝ × ℝ => (M.map fun it => it.1 * patInd S' it.2 t θ refl).sum) volume := by
    intro M hM θ refl; induction M with
    | nil => simp
    | cons x xs ih =>
        have h1 := (integrable_patInd hR hSm hSsub (hM x (List.mem_cons_self ..)).1
          (hM x (List.mem_cons_self ..)).2 θ refl).const_mul x.1
        have h2 := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        have hfn : (fun t : ℝ × ℝ => ((x :: xs).map fun it => it.1 * patInd S' it.2 t θ refl).sum) =
            (fun t => x.1 * patInd S' x.2 t θ refl) + (fun t => (xs.map fun it => it.1 * patInd S' it.2 t θ refl).sum) := by
          ext t; simp only [List.map_cons, List.sum_cons, Pi.add_apply]
        rw [hfn]; exact h1.add h2
  have hscore_int : ∀ θ refl, Integrable (fun t : ℝ × ℝ => scoreFn t θ refl) volume := fun θ refl => by
    have heq : (fun t => scoreFn t θ refl) = fun t => (allItems.map fun it => it.1 * patInd S' it.2 t θ refl).sum := by
      ext t; exact hscore_eq t θ refl
    rw [heq]; exact hint_list_t allItems hall_items_ok θ refl
  have hpat_θ_int : ∀ (ps : List (ℝ × ℝ)), ps ≠ [] → (∀ p ∈ ps, sqDist2 p (0, 0) ≤ 25) → ∀ refl,
      IntervalIntegrable (fun θ : ℝ => ∫ t : ℝ × ℝ, patInd S' ps t θ refl) volume 0 (2 * Real.pi) := fun ps hne hbd refl => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi]
    have hmeas_prod : Measurable (fun q : ℝ × (ℝ × ℝ) => patInd S' ps q.2 q.1 refl) := by
      have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) | ∀ p ∈ ps, rigid2 q.2 q.1 refl p ∈ S'} := by
        clear hne hbd
        induction ps with
        | nil => simp
        | cons p r ih =>
            have heq : {q : ℝ × (ℝ × ℝ) | ∀ q' ∈ p :: r, rigid2 q.2 q.1 refl q' ∈ S'} =
                ((fun q : ℝ × (ℝ × ℝ) => rigid2 q.2 q.1 refl p) ⁻¹' S') ∩ {q : ℝ × (ℝ × ℝ) | ∀ q' ∈ r, rigid2 q.2 q.1 refl q' ∈ S'} := by
              ext q; simp
            rw [heq]
            exact (hSm.preimage (by unfold rigid2 ortho2; cases refl <;> fun_prop)).inter ih
      have hfn : (fun q : ℝ × (ℝ × ℝ) => patInd S' ps q.2 q.1 refl) =
          ({q : ℝ × (ℝ × ℝ) | ∀ p ∈ ps, rigid2 q.2 q.1 refl p ∈ S'}).indicator (fun _ => (1 : ℝ)) := by
        ext q; unfold patInd Set.indicator; simp
      rw [hfn]; exact measurable_const.indicator hset
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (volume (disk2 x₀ (R + 5))).toReal)).mono'
      hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => by unfold patInd; split_ifs <;> norm_num)]
    have hle_ind : ∫ t : ℝ × ℝ, patInd S' ps t θ refl ≤
        ∫ t : ℝ × ℝ, (disk2 x₀ (R + 5)).indicator (fun _ => (1 : ℝ)) t := by
      refine integral_mono (integrable_patInd hR hSm hSsub hne hbd θ refl)
        ((integrable_indicator_iff (measurableSet_disk2 x₀ (R + 5))).mpr
          (integrableOn_const (hs := (volume_disk2_lt_top x₀ (by linarith)).ne))) fun t => ?_
      by_cases hmem : ∀ p ∈ ps, rigid2 t θ refl p ∈ S'
      · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hne
        have ht_in : t ∈ disk2 x₀ (R + 5) :=
          sqDist2_of_add_lt hR (hSsub (hmem p hp)) (by rw [sqDist2_ortho2]; exact hbd p hp)
        unfold patInd; rw [Set.indicator_of_mem ht_in]
        split_ifs; exact le_refl _
      · unfold patInd
        split_ifs; exact Set.indicator_nonneg (fun _ _ => by norm_num) _
    rw [integral_indicator (measurableSet_disk2 x₀ (R + 5)), setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle_ind
    exact hle_ind
  have hint_list_θ : ∀ (M : List (ℝ × List (ℝ × ℝ))), (∀ it ∈ M, it.2 ≠ [] ∧ ∀ p ∈ it.2, sqDist2 p (0, 0) ≤ 25) →
      ∀ refl, IntervalIntegrable (fun θ => ∫ t : ℝ × ℝ, (M.map fun it => it.1 * patInd S' it.2 t θ refl).sum) volume 0 (2 * Real.pi) := by
    intro M hM refl; induction M with
    | nil => simp
    | cons x xs ih =>
        have hrew : (fun θ => ∫ t : ℝ × ℝ, ((x :: xs).map fun it => it.1 * patInd S' it.2 t θ refl).sum) =
            fun θ => x.1 * (∫ t : ℝ × ℝ, patInd S' x.2 t θ refl) +
              (∫ t : ℝ × ℝ, (xs.map fun it => it.1 * patInd S' it.2 t θ refl).sum) := by
          ext θ; simp only [List.map_cons, List.sum_cons]
          rw [integral_add ((integrable_patInd hR hSm hSsub (hM x (List.mem_cons_self ..)).1
            (hM x (List.mem_cons_self ..)).2 θ refl).const_mul x.1)
            (hint_list_t xs (fun y hy => hM y (List.mem_cons_of_mem _ hy)) θ refl), integral_const_mul]
        rw [hrew]
        exact ((hpat_θ_int x.2 (hM x (List.mem_cons_self ..)).1 (hM x (List.mem_cons_self ..)).2 refl).const_mul x.1).add
          (ih (fun y hy => hM y (List.mem_cons_of_mem _ hy)))
  have havg_le : e2Avg scoreFn ≤ (bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal := by
    have ht_le : ∀ θ refl, (∫ t : ℝ × ℝ, scoreFn t θ refl) ≤ (bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal := fun θ refl => by
      have h1 := integral_mono (hscore_int θ refl) hrhs_int (fun t => hpt_le t θ refl)
      rw [integral_indicator (measurableSet_disk2 x₀ (R + 5)), setIntegral_const, smul_eq_mul, Measure.real] at h1
      linarith
    have hθ_le : ∀ refl, (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, scoreFn t θ refl) ≤
        (2 * Real.pi) * ((bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal) := fun refl => by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hint_θ : IntervalIntegrable (fun θ => ∫ t : ℝ × ℝ, scoreFn t θ refl) volume 0 (2 * Real.pi) := by
        have hrew_sc : (fun θ => ∫ t : ℝ × ℝ, scoreFn t θ refl) =
            fun θ => ∫ t : ℝ × ℝ, (allItems.map fun it => it.1 * patInd S' it.2 t θ refl).sum := by
          ext θ; congr 1; ext t; exact hscore_eq t θ refl
        rw [hrew_sc]; exact hint_list_θ allItems hall_items_ok refl
      have h1 := intervalIntegral.integral_mono_on h2pi hint_θ intervalIntegrable_const (fun θ _ => ht_le θ refl)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      exact h1
    unfold e2Avg
    have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
    have hsum := add_le_add (hθ_le false) (hθ_le true)
    have hfin : (1 / (4 * Real.pi)) * ((2 * Real.pi) * ((bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal) +
        (2 * Real.pi) * ((bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal)) =
        (bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal := by field_simp [Real.pi_ne_zero]; ring
    calc (1 / (4 * Real.pi)) * ((∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, scoreFn t θ false) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, scoreFn t θ true))
        ≤ (1 / (4 * Real.pi)) * _ := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (bInt : ℝ) * (volume (disk2 x₀ (R + 5))).toReal := hfin
  have he2_lin : ∀ L : List (ℝ × List (ℝ × ℝ)), (∀ it ∈ L, it.2 ≠ [] ∧ ∀ p ∈ it.2, sqDist2 p (0, 0) ≤ 25) →
      e2Avg (fun t θ refl => (L.map fun it => it.1 * patInd S' it.2 t θ refl).sum) =
      (L.map fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
    intro L hL
    induction L with
    | nil => unfold e2Avg; simp
    | cons x xs ih =>
        have hx := hL x (List.mem_cons_self ..)
        have hxs : ∀ it ∈ xs, it.2 ≠ [] ∧ ∀ p ∈ it.2, sqDist2 p (0, 0) ≤ 25 := fun y hy => hL y (List.mem_cons_of_mem _ hy)
        have hstep : ∀ refl, (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, ((x :: xs).map fun it => it.1 * patInd S' it.2 t θ refl).sum) =
            x.1 * (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, patInd S' x.2 t θ refl) +
            (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, (xs.map fun it => it.1 * patInd S' it.2 t θ refl).sum) := fun refl => by
          have hrew : (fun θ => ∫ t : ℝ × ℝ, ((x :: xs).map fun it => it.1 * patInd S' it.2 t θ refl).sum) =
              fun θ => x.1 * (∫ t : ℝ × ℝ, patInd S' x.2 t θ refl) +
                (∫ t : ℝ × ℝ, (xs.map fun it => it.1 * patInd S' it.2 t θ refl).sum) := by
            ext θ; simp only [List.map_cons, List.sum_cons]
            rw [integral_add ((integrable_patInd hR hSm hSsub hx.1 hx.2 θ refl).const_mul x.1)
              (hint_list_t xs hxs θ refl), integral_const_mul]
          rw [hrew, intervalIntegral.integral_add ((hpat_θ_int x.2 hx.1 hx.2 refl).const_mul x.1) (hint_list_θ xs hxs refl),
            intervalIntegral.integral_const_mul]
        have hih := ih hxs
        unfold e2Avg at hih ⊢
        rw [hstep false, hstep true, List.map_cons, List.sum_cons, ← hih]; ring
  have hscore_avg : e2Avg scoreFn = (allItems.map fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
    have heq : scoreFn = fun t θ refl => (allItems.map fun it => it.1 * patInd S' it.2 t θ refl).sum := by
      ext t θ refl; exact hscore_eq t θ refl
    rw [heq]; exact he2_lin allItems hall_items_ok
  have hv_sum : (vItems.map fun it => it.1 * e2Avg (patInd S' it.2)).sum = (vInt.sum : ℝ) * (volume S').toReal := by
    dsimp only [vItems]; rw [List.map_map]
    have heq : ((List.range 19).map ((fun it : ℝ × List (ℝ × ℝ) => it.1 * e2Avg (patInd S' it.2)) ∘
        fun i => ((vInt.getD i 0 : ℝ), [moserVert i]))).sum =
        ((List.range 19).map fun i => (vInt.getD i 0 : ℝ)).sum * (volume S').toReal := by
      have h1 : ∀ L : List Nat, (L.map fun i => (vInt.getD i 0 : ℝ) * e2Avg (patInd S' [moserVert i])).sum =
          (L.map fun i => (vInt.getD i 0 : ℝ)).sum * (volume S').toReal := by
        intro L; induction L with
        | nil => simp
        | cons i r ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [e2Avg_patInd_single hSm, ih, add_mul]
      exact h1 (List.range 19)
    rw [heq]; congr 1
    have hv_eq : ((List.range 19).map fun i => vInt.getD i 0) = vInt := by rfl
    have hcast_gen : ∀ L : List Nat, (L.map fun i => (vInt.getD i 0 : ℝ)).sum =
        ((L.map fun i => vInt.getD i 0).sum : ℝ) := fun L => by
      induction L with
      | nil => simp
      | cons i r ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    rw [hcast_gen (List.range 19), hv_eq]
  have hc_zero : (cItems.map fun it => it.1 * e2Avg (patInd S' it.2)).sum = 0 := by
    dsimp only [cItems]
    have hlen_unpack : ∀ n code, (unpackVerts n code).length = n := fun n => by
      induction n with
      | zero => intro _; rfl
      | succ k ihk => intro code; simp [unpackVerts, ihk]
    have hgen : ∀ L : List CongRec, (∀ c ∈ L, c ∈ allCongs) →
        ((L.flatMap fun c => [((c.2.2.2.2.2 : ℝ), (unpackVerts c.1 c.2.1).map moserVert),
          ((-c.2.2.2.2.2 : ℝ), (unpackVerts c.1 c.2.2.1).map moserVert)]).map fun it =>
            it.1 * e2Avg (patInd S' it.2)).sum = 0 := by
      intro L hL; induction L with
      | nil => simp
      | cons c r ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            List.map_nil, List.sum_nil, add_zero]
          have hs := checkOneCong_spec c (allCongs_ok c (hL c (List.mem_cons_self ..)))
          have hU_len : (unpackVerts c.1 c.2.1).length = c.1 := hlen_unpack c.1 c.2.1
          have hV_len : (unpackVerts c.1 c.2.2.1).length = c.1 := hlen_unpack c.1 c.2.2.1
          let uFn : Fin c.1 → ℝ × ℝ := fun a => moserVert ((unpackVerts c.1 c.2.1).getD a.1 0)
          let vFn : Fin c.1 → ℝ × ℝ := fun a => moserVert ((unpackVerts c.1 c.2.2.1).getD a.1 0)
          have hdist : ∀ a b : Fin c.1, sqDist2 (uFn a) (uFn b) = sqDist2 (vFn a) (vFn b) := fun a b => by
            have hua : (unpackVerts c.1 c.2.1).getD a.1 0 < 19 := by
              have hm : (unpackVerts c.1 c.2.1)[a.1]'(by omega) ∈ unpackVerts c.1 c.2.1 := List.getElem_mem _
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : a.1 < (unpackVerts c.1 c.2.1).length)] using hs.2.1 _ hm
            have hub : (unpackVerts c.1 c.2.1).getD b.1 0 < 19 := by
              have hm : (unpackVerts c.1 c.2.1)[b.1]'(by omega) ∈ unpackVerts c.1 c.2.1 := List.getElem_mem _
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : b.1 < (unpackVerts c.1 c.2.1).length)] using hs.2.1 _ hm
            have hva : (unpackVerts c.1 c.2.2.1).getD a.1 0 < 19 := by
              have hm : (unpackVerts c.1 c.2.2.1)[a.1]'(by omega) ∈ unpackVerts c.1 c.2.2.1 := List.getElem_mem _
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : a.1 < (unpackVerts c.1 c.2.2.1).length)] using hs.2.2.1 _ hm
            have hvb : (unpackVerts c.1 c.2.2.1).getD b.1 0 < 19 := by
              have hm : (unpackVerts c.1 c.2.2.1)[b.1]'(by omega) ∈ unpackVerts c.1 c.2.2.1 := List.getElem_mem _
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : b.1 < (unpackVerts c.1 c.2.2.1).length)] using hs.2.2.1 _ hm
            have hab : pqSqDist (coordsMoser.getD ((unpackVerts c.1 c.2.1).getD a.1 0) (0, 0, 0, 0))
                (coordsMoser.getD ((unpackVerts c.1 c.2.1).getD b.1 0) (0, 0, 0, 0)) =
                pqSqDist (coordsMoser.getD ((unpackVerts c.1 c.2.2.1).getD a.1 0) (0, 0, 0, 0))
                (coordsMoser.getD ((unpackVerts c.1 c.2.2.1).getD b.1 0) (0, 0, 0, 0)) := by
              rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
              · conv_lhs => rw [pqSqDist_symm]
                conv_rhs => rw [pqSqDist_symm]
                exact pqSqDist_eq_of_distClass_eq hub hua hvb hva (hs.2.2.2.2.2.2.2.2.2 b.1 b.2 a.1 hlt)
              · rw [heq]; unfold pqSqDist; simp
              · exact pqSqDist_eq_of_distClass_eq hua hub hva hvb (hs.2.2.2.2.2.2.2.2.2 a.1 a.2 b.1 hgt)
            have h1 := moserPt_sqDist (coordsMoser.getD ((unpackVerts c.1 c.2.1).getD a.1 0) (0, 0, 0, 0))
              (coordsMoser.getD ((unpackVerts c.1 c.2.1).getD b.1 0) (0, 0, 0, 0))
            have h2 := moserPt_sqDist (coordsMoser.getD ((unpackVerts c.1 c.2.2.1).getD a.1 0) (0, 0, 0, 0))
              (coordsMoser.getD ((unpackVerts c.1 c.2.2.1).getD b.1 0) (0, 0, 0, 0))
            rw [hab] at h1; dsimp only [uFn, vFn]; unfold moserVert; linarith
          obtain ⟨t₀, θ₀, r₀, hmap⟩ := exists_rigid2_of_sqDist_eq uFn vFn hdist
          have hmem_iff : ∀ q, q ∈ (unpackVerts c.1 c.2.2.1).map moserVert ↔
              ∃ p ∈ (unpackVerts c.1 c.2.1).map moserVert, rigid2 t₀ θ₀ r₀ p = q := by
            intro q; constructor
            · intro hq
              rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
              rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
              have hidx' : idx < c.1 := by omega
              refine ⟨uFn ⟨idx, hidx'⟩, ?_, ?_⟩
              · refine List.mem_map.mpr ⟨(unpackVerts c.1 c.2.1)[idx]'(by omega), List.getElem_mem _, ?_⟩
                dsimp only [uFn]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < (unpackVerts c.1 c.2.1).length)]
              · have hm := hmap ⟨idx, hidx'⟩
                dsimp only [vFn] at hm
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using hm
            · rintro ⟨p, hp, rfl⟩
              rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
              rcases List.mem_iff_getElem.mp hu with ⟨idx, hidx, rfl⟩
              have hidx' : idx < c.1 := by omega
              have hm := hmap ⟨idx, hidx'⟩
              have hu_eq : uFn ⟨idx, hidx'⟩ = moserVert ((unpackVerts c.1 c.2.1)[idx]'hidx) := by
                dsimp only [uFn]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
              have hv_eq : vFn ⟨idx, hidx'⟩ = moserVert ((unpackVerts c.1 c.2.2.1)[idx]'(by omega)) := by
                dsimp only [vFn]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < (unpackVerts c.1 c.2.2.1).length)]
              rw [hu_eq, hv_eq] at hm; rw [hm]
              exact List.mem_map_of_mem (List.getElem_mem _)
          have heq_avg := e2Avg_patInd_eq_of_rigid2 S' hmem_iff
          rw [heq_avg, ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]; ring
    exact hgen allCongs (fun _ h => h)
  have hp_sum : (pItems.map fun it => it.1 * e2Avg (patInd S' it.2)).sum =
      (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 (ind2 S') (pqRadius pq)) pairClassesPQ cInInt).sum := by
    dsimp only [pItems]; rw [List.map_map]
    have hrad_pos : ∀ m < 20, 0 < pqRadius (pairClassesPQ.getD m (0, 0)) := fun m hm => by
      have hchk : (List.range 20).all (fun k =>
          let pq := pairClassesPQ.getD k (0, 0)
          decide (0 < pq.1 ∧ pq.1 * pq.1 > 33 * pq.2 * pq.2)) = true := by rfl
      have hk := of_decide_eq_true ((List.all_eq_true.mp hchk) m (List.mem_range.mpr hm))
      unfold pqRadius
      apply Real.sqrt_pos.mpr
      have h1 : (0 : ℝ) < (pairClassesPQ.getD m (0, 0)).1 := by exact_mod_cast hk.1
      have hsq : 33 * ((pairClassesPQ.getD m (0, 0)).2 : ℝ) ^ 2 < ((pairClassesPQ.getD m (0, 0)).1 : ℝ) ^ 2 := by
        have : ((33 * (pairClassesPQ.getD m (0, 0)).2 * (pairClassesPQ.getD m (0, 0)).2 : Int) : ℝ) <
            (((pairClassesPQ.getD m (0, 0)).1 * (pairClassesPQ.getD m (0, 0)).1 : Int) : ℝ) := by exact_mod_cast hk.2
        push_cast at this; linarith
      have hs33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      have hpos_num : 0 < ((pairClassesPQ.getD m (0, 0)).1 : ℝ) + ((pairClassesPQ.getD m (0, 0)).2 : ℝ) * Real.sqrt 33 := by
        nlinarith [sq_nonneg (((pairClassesPQ.getD m (0, 0)).1 : ℝ) + ((pairClassesPQ.getD m (0, 0)).2 : ℝ) * Real.sqrt 33)]
      linarith
    have hpair_avg : ∀ p ∈ pairWeights,
        e2Avg (patInd S' [moserVert p.1, moserVert p.2.1]) =
        radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD p.2.2.1 (0, 0))) := fun p hp => by
      have hok := of_decide_eq_true ((List.all_eq_true.mp pairWeights_class_ok) p hp)
      have hrp := hrad_pos p.2.2.1 hok.2.2.2.1
      refine e2Avg_patInd_pair hrp ?_
      have h1 := moserPt_sqDist (coordsMoser.getD p.1 (0, 0, 0, 0)) (coordsMoser.getD p.2.1 (0, 0, 0, 0))
      rw [hok.2.2.2.2] at h1
      have hsq : (pqRadius (pairClassesPQ.getD p.2.2.1 (0, 0))) ^ 2 =
          (((pairClassesPQ.getD p.2.2.1 (0, 0)).1 : ℝ) + ((pairClassesPQ.getD p.2.2.1 (0, 0)).2 : ℝ) * Real.sqrt 33) / 12 := by
        unfold pqRadius; rw [Real.sq_sqrt]; linarith [sq_nonneg (pqRadius (pairClassesPQ.getD p.2.2.1 (0, 0))), h1,
          show 0 ≤ sqDist2 (moserPt (coordsMoser.getD p.1 (0, 0, 0, 0))) (moserPt (coordsMoser.getD p.2.1 (0, 0, 0, 0))) by unfold sqDist2; positivity]
      unfold moserVert; linarith
    have hgroup : ∀ (L : List (Nat × Nat × Nat × Int)), (∀ p ∈ L, p ∈ pairWeights) →
        (L.map fun p => (p.2.2.2 : ℝ) * e2Avg (patInd S' [moserVert p.1, moserVert p.2.1])).sum =
        ((List.range 20).map fun m =>
          ((((L.filter (fun p => p.2.2.1 == m)).map (fun p => (p.2.2.2 : Int))).sum : Int) : ℝ) *
            radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0)))).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons p r ih =>
          have hp := hL p (List.mem_cons_self ..)
          have hok := of_decide_eq_true ((List.all_eq_true.mp pairWeights_class_ok) p hp)
          have hm20 : p.2.2.1 < 20 := hok.2.2.2.1
          simp only [List.map_cons, List.sum_cons]
          rw [hpair_avg p hp, ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          have hsplit : ∀ (ms : List Nat), ms.Nodup →
              (ms.map fun m => (((((p :: r).filter (fun q => q.2.2.1 == m)).map (fun q => (q.2.2.2 : Int))).sum : Int) : ℝ) *
                radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0)))).sum =
              (if p.2.2.1 ∈ ms then (p.2.2.2 : ℝ) * radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD p.2.2.1 (0, 0))) else 0) +
              (ms.map fun m => ((((r.filter (fun q => q.2.2.1 == m)).map (fun q => (q.2.2.2 : Int))).sum : Int) : ℝ) *
                radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0)))).sum := by
            intro ms hnd; induction ms with
            | nil => simp
            | cons m mr ihm =>
                rcases List.nodup_cons.mp hnd with ⟨hmn, hnd'⟩
                simp only [List.map_cons, List.sum_cons, List.mem_cons]
                rw [ihm hnd', List.filter_cons]
                by_cases hpm : p.2.2.1 = m
                · subst hpm; simp only [beq_self_eq_true, ↓reduceIte, true_or, hmn, List.map_cons, List.sum_cons, Int.cast_add]; ring
                · have hbeq : (p.2.2.1 == m) = false := beq_false_of_ne hpm
                  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hpm, false_or]; ring
          have hfinal := hsplit (List.range 20) List.nodup_range
          simp only [List.mem_range, hm20, ↓reduceIte] at hfinal
          exact hfinal.symm
    have h1 : (pairWeights.map ((fun it : ℝ × List (ℝ × ℝ) => it.1 * e2Avg (patInd S' it.2)) ∘
        fun p => ((p.2.2.2 : ℝ), [moserVert p.1, moserVert p.2.1]))).sum =
        ((List.range 20).map fun m =>
          (cInInt.getD m 0 : ℝ) * radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0)))).sum := by
      have hg := hgroup pairWeights (fun _ h => h)
      exact hg.trans (congrArg List.sum (List.map_congr_left fun m hm => by
        have hsum_m := of_decide_eq_true ((List.all_eq_true.mp pairWeights_sum_ok) m hm)
        rw [hsum_m]))
    rw [h1]
    have hzip_eq : ∀ (n : Nat) (pqs : List (Int × Int)) (cs : List Int),
        pqs.length = n → cs.length = n →
        ((List.range n).map fun m => (cs.getD m 0 : ℝ) * radAutocorr2 (ind2 S') (pqRadius (pqs.getD m (0, 0)))).sum =
        (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 (ind2 S') (pqRadius pq)) pqs cs).sum := by
      intro n; induction n with
      | zero => intro pqs cs hp hc; cases pqs <;> cases cs <;> simp at hp hc ⊢
      | succ n ihn =>
          intro pqs cs hp hc
          cases pqs with | nil => simp at hp | cons pq pr =>
          cases cs with | nil => simp at hc | cons c cr =>
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
            List.zipWith_cons_cons, List.sum_cons]
          simp only [List.getD_cons_zero]
          congr 1; exact ihn pr cr (by simpa using hp) (by simpa using hc)
    exact hzip_eq 20 pairClassesPQ cInInt (by decide) (by decide)
  rw [hscore_avg] at havg_le
  dsimp only [allItems] at havg_le
  simp only [List.map_append, List.sum_append] at havg_le
  rw [hv_sum, hp_sum, hc_zero, add_zero] at havg_le
  exact havg_le

end C100a
