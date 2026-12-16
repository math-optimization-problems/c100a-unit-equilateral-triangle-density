module

public import C100a.SwarProbeBridge
import Mathlib.Tactic

/-!
# Soundness of `checkSwarShard12`, `checkBridgeShard`, `sideToWM`, `checkAggShard` (`C_100a v2.1`)
-/

@[expose] public section

namespace C100a

/-! ## 1. `Nat` Word-Sum Helpers & `evalWM` Congruence -/

def wmRawP (wm : List (Nat × Nat × Nat)) (k : Nat) : Nat :=
  (wm.map fun e => if e.1 == k then e.2.1 else 0).sum

def wmRawN (wm : List (Nat × Nat × Nat)) (k : Nat) : Nat :=
  (wm.map fun e => if e.1 == k then e.2.2 else 0).sum

theorem laneGet_list_sum (N : Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, x < 2 ^ (64 * N)) →
    (∀ i < N, (xs.map fun x => laneGet x i).sum < 2 ^ 64) →
    xs.sum < 2 ^ (64 * N) ∧ ∀ i < N, laneGet xs.sum i = (xs.map fun x => laneGet x i).sum
  | [], _, _ => ⟨Nat.two_pow_pos _, fun _ _ => by simp [laneGet]⟩
  | x :: r, hx, hs => by
      have hx0 := hx x (List.mem_cons_self ..)
      have hxr := fun y hy => hx y (List.mem_cons_of_mem _ hy)
      have hsr : ∀ i < N, (r.map fun y => laneGet y i).sum < 2 ^ 64 := fun i hi => by
        have := hs i hi; simp at this; omega
      obtain ⟨hr_lt, hr_eq⟩ := laneGet_list_sum N r hxr hsr
      have ha := laneGet_add_no_carry N x r.sum hx0 hr_lt (fun i hi => by
        rw [hr_eq i hi]; have := hs i hi; simpa using this)
      exact ⟨ha.1, fun i hi => by simp only [List.sum_cons, List.map_cons, ha.2 i hi, hr_eq i hi]⟩

theorem laneGet_finset_sum {ι : Type*} (N : Nat) (s : Finset ι) (f : ι → Nat)
    (hx : ∀ a ∈ s, f a < 2 ^ (64 * N))
    (hs : ∀ i < N, (∑ a ∈ s, laneGet (f a) i) < 2 ^ 64) :
    (∑ a ∈ s, f a) < 2 ^ (64 * N) ∧ ∀ i < N, laneGet (∑ a ∈ s, f a) i = ∑ a ∈ s, laneGet (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Nat.two_pow_pos _, fun _ _ => by simp [laneGet]⟩
  | @insert a t hat ih =>
      have ha := hx a (Finset.mem_insert_self a t)
      have hxt := fun b hb => hx b (Finset.mem_insert_of_mem hb)
      have hst : ∀ i < N, (∑ b ∈ t, laneGet (f b) i) < 2 ^ 64 := fun i hi => by
        have := hs i hi; rw [Finset.sum_insert hat] at this; omega
      obtain ⟨ht_lt, ht_eq⟩ := ih hxt hst
      have hadd := laneGet_add_no_carry N (f a) (∑ b ∈ t, f b) ha ht_lt (fun i hi => by
        rw [ht_eq i hi]; have := hs i hi; rwa [Finset.sum_insert hat] at this)
      rw [Finset.sum_insert hat]
      exact ⟨hadd.1, fun i hi => by rw [Finset.sum_insert hat, hadd.2 i hi, ht_eq i hi]⟩

theorem testBit_sub_iff (t m : Nat) :
    ((t &&& m) == t) = true ↔ ∀ b, Nat.testBit t b = true → Nat.testBit m b = true := by
  simp only [beq_iff_eq]; constructor
  · intro h b hb; have := congrArg (fun z => Nat.testBit z b) h; rwa [Nat.testBit_and, hb, Bool.true_and] at this
  · intro h; apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_and]
    cases hb : Nat.testBit t b
    · simp
    · simp [h b hb]

theorem noTri_mono {tris : List Nat} {a b : Nat} (hsub : (a &&& b) == a) (hb : noTri tris b = true) :
    noTri tris a = true := by
  simp only [noTri, List.all_eq_true, Bool.not_eq_true'] at hb ⊢
  intro t ht; have hbt := hb t ht
  cases ha : isSub t a
  · rfl
  · exfalso; have h1 := (testBit_sub_iff t a).mp ha
    have h2 := (testBit_sub_iff a b).mp hsub
    have h3 : isSub t b = true := (testBit_sub_iff t b).mpr (fun k hk => h2 k (h1 k hk))
    rw [h3] at hbt; exact Bool.false_ne_true hbt.symm

theorem evalWM_eq_of_wmCoeff_eq {xs ys : List (Nat × Nat × Nat)}
    (h : ∀ k, wmCoeff xs k = wmCoeff ys k) (m : Nat) : evalWM xs m = evalWM ys m := by
  have hex : ∀ (ls : List (Nat × Nat × Nat)), ∃ d, ∀ e ∈ ls, e.1 < 2 ^ d := by
    intro ls; induction ls with
    | nil => exact ⟨0, fun _ h => by simp at h⟩
    | cons e r ih =>
        obtain ⟨d, hd⟩ := ih
        refine ⟨max d (e.1 + 1), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (le_trans (Nat.le_succ _) (le_max_right _ _)))
        · exact lt_of_lt_of_le (hd x hx') (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  obtain ⟨d, hd⟩ := hex (xs ++ ys)
  rw [evalWM_eq_sum_range (dHi := d) (fun e he => hd e (List.mem_append_left _ he)),
      evalWM_eq_sum_range (dHi := d) (fun e he => hd e (List.mem_append_right _ he))]
  simp_rw [h]

theorem laneGet_zero_of_lt_pow {N x i : Nat} (hx : x < 2 ^ (64 * N)) (hi : N ≤ i) : laneGet x i = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 64
  · rw [testBit_laneGet_eq _ i k hk, Nat.zero_testBit]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [Nat.zero_testBit]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ## 2. `checkBridgeShard_sound` -/

theorem evalMCFromSos_eq (mcUnp : List (Nat × Nat × Nat))
    (hok : ∀ e ∈ mcUnp, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
      ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ 48 ∧ laneGet e.2.2 i < 2 ^ 48) (mc : Nat) :
    evalMCFromSos (mcUnp.map fun e => (e.1, sos12W e.2.1, sos12W e.2.2)) mc = evalWM mcUnp mc := by
  have hlo : mc &&& 4095 < 2 ^ 12 := by
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have haux : ∀ (xs : List (Nat × Nat × Nat)) (acc : Int),
      (∀ e ∈ xs, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
        ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ 48 ∧ laneGet e.2.2 i < 2 ^ 48) →
      (xs.map fun e => (e.1, sos12W e.2.1, sos12W e.2.2)).foldl
        (fun s e => if (e.1 &&& (mc >>> 12)) == e.1 then s + Int.ofNat (laneGet e.2.1 (mc &&& 4095)) - Int.ofNat (laneGet e.2.2 (mc &&& 4095)) else s) acc =
      acc + evalWM xs mc := by
    intro xs; induction xs with
    | nil => intro acc _; simp [evalWM]
    | cons e r ih =>
        intro acc hx
        have he := hx e (List.mem_cons_self ..)
        simp only [List.map_cons, List.foldl_cons]
        rw [ih _ (fun x h => hx x (List.mem_cons_of_mem _ h))]
        have heval_cons : evalWM (e :: r) mc =
            (if (e.1 &&& (mc >>> 12)) == e.1 then evalMonoW e.2.1 e.2.2 (mc &&& 4095) else 0) + evalWM r mc := by
          unfold evalWM; simp only [List.map_cons, List.sum_cons]
        rw [heval_cons]
        have hev := evalMonoW_eq_sos12 hlo ⟨he.1, fun i hi => (he.2.2 i hi).1⟩ ⟨he.2.1, fun i hi => (he.2.2 i hi).2⟩
        clear hx he hok ih heval_cons
        split_ifs
        · simp only [hev, Int.ofNat_eq_natCast]; omega
        · omega
  simpa [evalMCFromSos] using haux mcUnp 0 hok

theorem testBit_foldl_or_pat (pats : List (Nat × Nat)) (mask pos : Nat) :
    ∀ acc, Nat.testBit (pats.foldl (fun a t => if (t.1 &&& mask) == t.1 then a ||| t.2 else a) acc) pos =
      (Nat.testBit acc pos || pats.any (fun t => ((t.1 &&& mask) == t.1) && Nat.testBit t.2 pos)) := by
  induction pats with
  | nil => intro acc; simp
  | cons p r ih =>
      intro acc; simp only [List.foldl_cons, List.any_cons, ih]
      by_cases hp : (p.1 &&& mask) == p.1
      · simp [hp, Nat.testBit_or, Bool.or_assoc]
      · simp [hp]

theorem checkBridgeBits_sound (kB aL capL capR : Nat) (budget : Int) (actPats : List (Nat × Nat))
    (hcapL_lt : capL < 2 ^ (64 * 2 ^ kB))
    (hcapR_lt : capR < 2 ^ (64 * 2 ^ kB)) (hcapR_62 : ∀ i < 2 ^ kB, laneGet capR i < 2 ^ 62) :
    ∀ (n bl0 bl : Nat), n ≤ kB → bl0 < 2 ^ kB → bl < 2 ^ kB →
      (∀ j < n, Nat.testBit bl0 j = false) →
      (∀ j, n ≤ j → Nat.testBit bl j = Nat.testBit bl0 j) →
      (∀ j < n, Nat.testBit bl j = true → Nat.testBit aL j = true) →
      checkBridgeBits aL capL capR (repLane2 laneHalf kB) (repLane2 1 kB) budget actPats n bl0 = true →
      ∀ br < 2 ^ kB,
        (∀ p ∈ actPats, (p.1 &&& bl) == p.1 → Nat.testBit p.2 (64 * br + 63) = false) →
        ((laneGet capL bl : Int) - (capBiasVal : Int)) + ((laneGet capR br : Int) - (capBiasVal : Int)) ≤ budget
  | 0, bl0, bl, _, _, _, _, heq, _, hok, br, hbr, hforb => by
      have hbl : bl = bl0 := Nat.eq_of_testBit_eq (fun j => heq j (Nat.zero_le j))
      subst hbl
      simp only [checkBridgeBits, Bool.or_eq_true, decide_eq_true_eq] at hok
      set rem : Int := budget + Int.ofNat capBiasVal + Int.ofNat capBiasVal - Int.ofNat (laneGet capL bl)
      by_cases hbad : rem < 0 ∨ rem ≥ Int.ofNat laneHalf
      · simp only [hbad, ↓reduceIte] at hok; exact absurd hok Bool.false_ne_true
      · push Not at hbad
        have hbad' : ¬ (rem < 0 ∨ rem ≥ Int.ofNat laneHalf) := fun hc => by rcases hc with h1 | h2 <;> omega
        simp only [hbad', ↓reduceIte] at hok
        set forbR := actPats.foldl (fun acc t => if (t.1 &&& bl) == t.1 then acc ||| t.2 else acc) 0
        have hf0 : Nat.testBit forbR (64 * br + 63) = false := by
          rw [testBit_foldl_or_pat]; simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_false]
          intro p hp; by_cases hs : (p.1 &&& bl) == p.1
          · simp [hs, hforb p hp hs]
          · simp [hs]
        have hne_all : (forbR == repLane2 laneHalf kB) = false := by
          apply beq_false_of_ne; intro hc
          have := congrArg (fun z => Nat.testBit z (64 * br + 63)) hc
          rw [hf0, ← testBit_laneGet_eq _ br 63 (by omega), (repLane2_spec kB (by decide)).2 br hbr] at this
          exact Bool.false_ne_true (this.trans (by decide))
        simp only [hne_all, Bool.false_eq_true, ↓reduceIte] at hok
        have hrem_lt : rem.toNat < laneHalf :=
          Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hbad.1]; exact hbad.2)
        have hlv_eq : (laneHalf + rem.toNat) * repLane2 1 kB = repLane2 (laneHalf + rem.toNat) kB :=
          mul_repLane2_one kB (by unfold laneHalf at hrem_lt ⊢; omega)
        have hlv_sp := repLane2_spec (v := laneHalf + rem.toNat) kB (by unfold laneHalf at hrem_lt ⊢; omega)
        rw [hlv_eq] at hok
        have hchk := swarCheckVecFast_sound kB hcapR_lt
          (fun i hi => lt_trans (hcapR_62 i hi) (by decide)) hlv_sp.1
          (fun i hi => ⟨hlv_sp.2 i hi, hrem_lt⟩) hok br hbr
        rcases hchk with h1 | h2
        · rw [hf0] at h1; exact absurd h1 Bool.false_ne_true
        · dsimp only [rem] at h2 hbad; simp only [Int.ofNat_eq_natCast] at h2 hbad ⊢; omega
  | n + 1, bl0, bl, hnk, hbl0, hbl, hz, heq, haL, hok, br, hbr, hforb => by
      simp only [checkBridgeBits, Bool.and_eq_true] at hok
      by_cases hbn : Nat.testBit bl n = true
      · have han : Nat.testBit aL n = true := haL n (by omega) hbn
        simp only [han, ↓reduceIte] at hok
        have hbl1_lt : bl0 ||| (1 <<< n) < 2 ^ kB := by
          apply lt_two_pow_of_testBit; intro j hj
          rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hbl0 (Nat.pow_le_pow_right (by omega) hj))
          simp [h0, show ¬ n = j by omega]
        exact checkBridgeBits_sound kB aL capL capR budget actPats hcapL_lt hcapR_lt hcapR_62
          n (bl0 ||| (1 <<< n)) bl (by omega) hbl1_lt hbl
          (fun j hj => by rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, hz j (by omega)]; simp [show ¬ n = j by omega])
          (fun j hj => by
            rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            by_cases hjn : j = n
            · subst hjn; simp [hbn]
            · simp [heq j (by omega), show ¬ n = j by omega])
          (fun j hj => haL j (by omega)) hok.2 br hbr hforb
      · have hbnf : Nat.testBit bl n = false := Bool.eq_false_iff.mpr hbn
        exact checkBridgeBits_sound kB aL capL capR budget actPats hcapL_lt hcapR_lt hcapR_62
          n bl0 bl (by omega) hbl0 hbl
          (fun j hj => hz j (by omega))
          (fun j hj => by
            by_cases hjn : j = n
            · subst hjn; rw [hbnf, hz j (by omega)]
            · exact heq j (by omega))
          (fun j hj => haL j (by omega)) hok.1 br hbr hforb

theorem checkBridgeShard_sound (kB : Nat) (cTris symC : List Nat) (c2l1 : List (Nat × Nat))
    (lrTris : List (Nat × Nat × Nat)) (Bp : Int) (mC : List (Nat × List (Nat × Nat)))
    (capFn : Nat → Nat × Nat) (lo cnt : Nat)
    (hlr : ∀ t ∈ lrTris, t.2.1 < 2 ^ kB ∧ t.2.2 < 2 ^ kB)
    (hok : checkBridgeShard kB (repLane2 laneHalf kB) (repLane2 1 kB) (repLane2 (3 * laneBias) kB)
      ((List.range kB).map fun b => bitHighPow2 kB b (repLane2 laneHalf kB))
      cTris symC c2l1 lrTris Bp mC capFn lo cnt = true)
    (mc ml mr : Nat) (hlo : lo ≤ mc) (hhi : mc < lo + cnt)
    (hnc : noTri cTris mc = true)
    (_hcL : ∀ p ∈ c2l1, (p.1 &&& mc) == p.1 → (p.2 &&& ml) != p.2)
    (_hcR : ∀ p ∈ c2l1, (p.1 &&& symMcOf symC mc) == p.1 → (p.2 &&& mr) != p.2)
    (hlr_free : ∀ t ∈ lrTris, (t.1 &&& mc) == t.1 → (t.2.1 &&& ml) == t.2.1 → (t.2.2 &&& mr) != t.2.2) :
    let smc := symMcOf symC mc
    let cpL := capFn mc; let cpR := capFn smc
    cpL.1 ≤ kB ∧ cpR.1 ≤ kB ∧
    evalWM (unpackWMSparse mC) mc +
      ((laneGet cpL.2 (ml % 2 ^ cpL.1) : Int) - (capBiasVal : Int)) +
      ((laneGet cpR.2 (mr % 2 ^ cpR.1) : Int) - (capBiasVal : Int)) ≤ Bp := by
  unfold checkBridgeShard at hok
  obtain ⟨hok1, hok2⟩ := (Bool.and_eq_true _ _).mp hok
  have hmc_ok := wmOk_of_topMask (bits := 48) (by omega) hok1
  have hone := checkBridgeRange_sound cTris _ cnt lo mc hok2 hlo hhi hnc
  dsimp only at hone
  set smc := symMcOf symC mc
  set fL := forbC2Of c2l1 mc
  set fR := forbC2Of c2l1 smc
  set aL := lrTris.foldl (fun acc t => if (t.1 &&& mc) == t.1 && (t.2.1 &&& fL) == 0 && (t.2.2 &&& fR) == 0 then acc ||| t.2.1 else acc) 0
  set cpL := capFn mc; set cpR := capFn smc
  split at hone
  · exact absurd hone Bool.false_ne_true
  · rename_i h1_raw
    have h1_b : (decide (cpL.1 ≤ kB ∧ cpR.1 ≤ kB) &&
        allLanesLt62N (64 <<< cpL.1) (ttbMaskOf cpL.1) cpL.2 &&
        allLanesLt62N (64 <<< cpR.1) (ttbMaskOf cpR.1) cpR.2) = true := by
      rcases Bool.eq_false_or_eq_true (decide (cpL.1 ≤ kB ∧ cpR.1 ≤ kB) &&
        allLanesLt62N (64 <<< cpL.1) (ttbMaskOf cpL.1) cpL.2 &&
        allLanesLt62N (64 <<< cpR.1) (ttbMaskOf cpR.1) cpR.2) with ht | hf
      · exact ht
      · exact absurd ((congrArg (!·) hf).trans rfl) h1_raw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1_b
    have h1 : cpL.1 ≤ kB ∧ cpR.1 ≤ kB ∧
        allLanesLt62N (64 <<< cpL.1) (ttbMaskOf cpL.1) cpL.2 = true ∧
        allLanesLt62N (64 <<< cpR.1) (ttbMaskOf cpR.1) cpR.2 = true :=
      ⟨h1_b.1.1.1, h1_b.1.1.2, h1_b.1.2, h1_b.2⟩
    set capL := dupPow2 (64 <<< cpL.1) (kB - cpL.1) cpL.2
    set capR := dupPow2 (64 <<< cpR.1) (kB - cpR.1) cpR.2
    split at hone
    · exact absurd hone Bool.false_ne_true
    · rename_i h2_raw
      have h2_b : (allLanesLt62N (64 <<< kB) (repLane2 (3 * laneBias) kB) capL &&
          allLanesLt62N (64 <<< kB) (repLane2 (3 * laneBias) kB) capR &&
          checkInvarBits aL capL ((List.range kB).map fun b => (b, lowMaskPow2 kB b))) = true := by
        rcases Bool.eq_false_or_eq_true (allLanesLt62N (64 <<< kB) (repLane2 (3 * laneBias) kB) capL &&
          allLanesLt62N (64 <<< kB) (repLane2 (3 * laneBias) kB) capR &&
          checkInvarBits aL capL ((List.range kB).map fun b => (b, lowMaskPow2 kB b))) with ht | hf
        · exact ht
        · exact absurd ((congrArg (!·) hf).trans rfl) h2_raw
      simp only [Bool.and_eq_true] at h2_b
      have h2 : allLanesLt62N (64 <<< kB) (repLane2 (3 * laneBias) kB) capL = true ∧
          allLanesLt62N (64 <<< kB) (repLane2 (3 * laneBias) kB) capR = true ∧
          checkInvarBits aL capL ((List.range kB).map fun b => (b, lowMaskPow2 kB b)) = true :=
        ⟨h2_b.1.1, h2_b.1.2, h2_b.2⟩
      have hcL_sp := allLanesLt62N_sound kB (by simpa [Nat.shiftLeft_eq] using h2.1)
      have hcR_sp := allLanesLt62N_sound kB (by simpa [Nat.shiftLeft_eq] using h2.2.1)
      have hcpL_sp := allLanesLt62N_sound cpL.1 (by simpa [Nat.shiftLeft_eq, ttbMaskOf] using h1.2.2.1)
      have hcpR_sp := allLanesLt62N_sound cpR.1 (by simpa [Nat.shiftLeft_eq, ttbMaskOf] using h1.2.2.2)
      set bl := (ml % 2 ^ kB) &&& aL
      set br := mr % 2 ^ kB
      have hbl_lt : bl < 2 ^ kB := lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (Nat.two_pow_pos _))
      have hbr_lt : br < 2 ^ kB := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hact_mem : ∀ p ∈ lrTris.foldl (fun (acc : List (Nat × Nat)) t =>
            if (t.1 &&& mc) == t.1 && (t.2.1 &&& fL) == 0 && (t.2.2 &&& fR) == 0 then
              (t.2.1, patHighW ((List.range kB).map fun b => bitHighPow2 kB b (repLane2 laneHalf kB)) (repLane2 laneHalf kB) t.2.2) :: acc
            else acc) [],
          ∃ t ∈ lrTris, (t.1 &&& mc) == t.1 ∧ (t.2.1 &&& fL) == 0 ∧ (t.2.2 &&& fR) == 0 ∧
            p.1 = t.2.1 ∧ p.2 = patHighW ((List.range kB).map fun b => bitHighPow2 kB b (repLane2 laneHalf kB)) (repLane2 laneHalf kB) t.2.2 := by
        have hfold : ∀ (ls : List (Nat × Nat × Nat)) (acc : List (Nat × Nat)) p,
            p ∈ ls.foldl (fun a t => if (t.1 &&& mc) == t.1 && (t.2.1 &&& fL) == 0 && (t.2.2 &&& fR) == 0 then
              (t.2.1, patHighW ((List.range kB).map fun b => bitHighPow2 kB b (repLane2 laneHalf kB)) (repLane2 laneHalf kB) t.2.2) :: a else a) acc →
            p ∈ acc ∨ ∃ t ∈ ls, (t.1 &&& mc) == t.1 ∧ (t.2.1 &&& fL) == 0 ∧ (t.2.2 &&& fR) == 0 ∧
              p.1 = t.2.1 ∧ p.2 = patHighW ((List.range kB).map fun b => bitHighPow2 kB b (repLane2 laneHalf kB)) (repLane2 laneHalf kB) t.2.2 := by
          intro ls; induction ls with
          | nil => intro acc p hp; left; exact hp
          | cons t r ih =>
              intro acc p hp; simp only [List.foldl_cons] at hp
              rcases ih _ p hp with ha | ⟨u, hu, rest⟩
              · split_ifs at ha with ht
                · rcases List.mem_cons.mp ha with rfl | ha'
                  · simp only [Bool.and_eq_true] at ht; right; exact ⟨t, List.mem_cons_self .., ht.1.1, ht.1.2, ht.2, rfl, rfl⟩
                  · left; exact ha'
                · left; exact ha
              · right; exact ⟨u, List.mem_cons_of_mem _ hu, rest⟩
        intro p hp; rcases hfold lrTris [] p hp with h | h; simp at h; exact h
      have hforb_ok : ∀ p ∈ lrTris.foldl (fun (acc : List (Nat × Nat)) t =>
            if (t.1 &&& mc) == t.1 && (t.2.1 &&& fL) == 0 && (t.2.2 &&& fR) == 0 then
              (t.2.1, patHighW ((List.range kB).map fun b => bitHighPow2 kB b (repLane2 laneHalf kB)) (repLane2 laneHalf kB) t.2.2) :: acc
            else acc) [],
          (p.1 &&& bl) == p.1 → Nat.testBit p.2 (64 * br + 63) = false := by
        intro p hp hsub
        obtain ⟨t, ht, htc, _, _, hp1, hp2⟩ := hact_mem p hp
        rw [hp1] at hsub; rw [hp2]
        have hbh : ((List.range kB).map fun b => bitHighPow2 kB b (repLane2 laneHalf kB)).length = kB := by simp
        have hps := patHighW_sound ((List.range kB).map fun b => bitHighPow2 kB b (repLane2 laneHalf kB))
          (pat := t.2.2) (i := br)
          (fun j hj => by simp [hbh] at hj; simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; exact testBit_bitHighPow2 hj hbr_lt)
          (by rw [hbh]; exact (hlr t ht).2) (by rw [hbh]; exact hbr_lt)
        rw [hbh] at hps; rw [hps]
        have htl_ml : ((t.2.1 &&& ml) == t.2.1) = true := (testBit_sub_iff _ _).mpr fun b hb => by
          have := (testBit_sub_iff _ _).mp hsub b hb
          dsimp only [bl] at this; rw [Nat.testBit_and, Nat.testBit_mod_two_pow] at this
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
        have hnf := hlr_free t ht htc htl_ml
        cases hr : (t.2.2 &&& br) == t.2.2
        · rfl
        · exfalso
          have htr_mr : ((t.2.2 &&& mr) == t.2.2) = true := (testBit_sub_iff _ _).mpr fun b hb => by
            have := (testBit_sub_iff _ _).mp hr b hb
            dsimp only [br] at this; rw [Nat.testBit_mod_two_pow] at this
            simp only [Bool.and_eq_true] at this; exact this.2
          rw [bne_iff_ne] at hnf; exact hnf (beq_iff_eq.mp htr_mr)
      have hcb := checkBridgeBits_sound kB aL capL capR _ _ hcL_sp.1 hcR_sp.1 hcR_sp.2
        kB 0 bl le_rfl (Nat.two_pow_pos _) hbl_lt (fun _ _ => Nat.zero_testBit _)
        (fun j hj => by rw [Nat.zero_testBit]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hbl_lt (Nat.pow_le_pow_right (by omega) hj)))
        (fun j _ hj => by dsimp only [bl] at hj; rw [Nat.testBit_and, Bool.and_eq_true] at hj; exact hj.2)
        hone br hbr_lt hforb_ok
      have hinv := checkInvarBits_sound hcL_sp.1 h2.2.2 (ml % 2 ^ kB) (Nat.mod_lt _ (Nat.two_pow_pos _))
      have hdL := dupPow2_spec (kB - cpL.1) (2 ^ cpL.1) cpL.2 (Nat.two_pow_pos _) hcpL_sp.1
      have hdR := dupPow2_spec (kB - cpR.1) (2 ^ cpR.1) cpR.2 (Nat.two_pow_pos _) hcpR_sp.1
      have hpowL : 2 ^ cpL.1 * 2 ^ (kB - cpL.1) = 2 ^ kB := by rw [← Nat.pow_add]; congr 1; omega
      have hpowR : 2 ^ cpR.1 * 2 ^ (kB - cpR.1) = 2 ^ kB := by rw [← Nat.pow_add]; congr 1; omega
      have hcapL_eq : laneGet capL bl = laneGet cpL.2 (ml % 2 ^ cpL.1) := by
        rw [← hinv]; dsimp only [capL]; rw [Nat.shiftLeft_eq]
        rw [hdL.2 _ (by rw [hpowL]; exact Nat.mod_lt _ (Nat.two_pow_pos _)),
            Nat.mod_mod_of_dvd ml (Nat.pow_dvd_pow 2 h1.1)]
      have hcapR_eq : laneGet capR br = laneGet cpR.2 (mr % 2 ^ cpR.1) := by
        dsimp only [capR]; rw [Nat.shiftLeft_eq]
        rw [hdR.2 _ (by rw [hpowR]; exact hbr_lt), Nat.mod_mod_of_dvd mr (Nat.pow_dvd_pow 2 h1.2.1)]
      rw [hcapL_eq, hcapR_eq, evalMCFromSos_eq _ hmc_ok mc] at hcb
      exact ⟨h1.1, h1.2.1, by rw [add_assoc]; exact le_sub_iff_add_le'.mp hcb⟩

/-! ## 3. `scatterSwaps_spec`, `sliceHiRec_spec`, `sideToWM_sound`, `checkAggShard_sound` -/

private theorem listSwap_invol (xs : List Nat) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    listSwap (listSwap xs i j) i j = xs := by
  apply List.ext_getElem (by rw [listSwap_len, listSwap_len])
  intro k hk1 hk2
  have h1 := listSwap_getD (listSwap xs i j) (k := k) (by rw [listSwap_len]; exact hi) (by rw [listSwap_len]; exact hj)
  rw [list_getD_eq_getElem _ _ hk1] at h1; rw [h1]
  have h2 := listSwap_getD xs (k := i) hi hj
  have h3 := listSwap_getD xs (k := j) hi hj
  have h4 := listSwap_getD xs (k := k) hi hj
  by_cases hkj : k = j
  · subst hkj; rw [ite_eq_left rfl, h2]; by_cases hij : i = k <;> simp [hij, hj]
  · rw [ite_eq_right hkj]
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl, h3, ite_eq_left rfl, list_getD_eq_getElem _ _ hi]
    · rw [ite_eq_right hki, h4, ite_eq_right hkj, ite_eq_right hki, list_getD_eq_getElem _ _ hk2]

private theorem applySwapsList_len (sw : List (Nat × Nat)) (xs : List Nat) :
    (applySwapsList sw xs).length = xs.length := by
  induction sw generalizing xs with
  | nil => rfl
  | cons q r ih => simp only [applySwapsList, List.foldl_cons]; rw [← applySwapsList, ih, listSwap_len]

private theorem applySwapsList_rev_cancel : ∀ (sw : List (Nat × Nat)) (xs : List Nat),
    (∀ q ∈ sw, q.1 < xs.length ∧ q.2 < xs.length) →
    applySwapsList sw (applySwapsList sw.reverse xs) = xs
  | [], xs, _ => rfl
  | (i, j) :: r, xs, h => by
      have hij := h (i, j) (List.mem_cons_self ..)
      simp only [List.reverse_cons, applySwapsList, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [listSwap_invol _ (by rw [← applySwapsList, applySwapsList_len]; exact hij.1)
        (by rw [← applySwapsList, applySwapsList_len]; exact hij.2)]
      exact applySwapsList_rev_cancel r xs (fun q hq => h q (List.mem_cons_of_mem _ hq))

private def scatterAsc : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | p :: rest, r => if r < p then (r, p) :: scatterAsc rest (r + 1) else scatterAsc rest (r + 1)

private theorem scatterSwapsAux_rev : ∀ (ys : List Nat) (r : Nat) (acc : List (Nat × Nat)),
    (scatterSwapsAux ys r acc).reverse = acc.reverse ++ scatterAsc ys r
  | [], _, acc => by simp [scatterSwapsAux, scatterAsc]
  | p :: rest, r, acc => by
      simp only [scatterSwapsAux, scatterAsc]
      split_ifs
      · rw [scatterSwapsAux_rev]; simp [List.append_assoc]
      · rw [scatterSwapsAux_rev]

private theorem scatterSwapsAux_bd : ∀ (ys : List Nat) (r : Nat) (acc : List (Nat × Nat)) (q : Nat × Nat),
    q ∈ scatterSwapsAux ys r acc → q ∈ acc ∨ (q.1 < q.2 ∧ q.2 ∈ ys)
  | [], _, _, _, h => Or.inl h
  | p :: rest, r, acc, q, h => by
      simp only [scatterSwapsAux] at h
      rcases scatterSwapsAux_bd rest (r + 1) _ q h with ha | ⟨h1, h2⟩
      · split_ifs at ha with hrp
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact Or.inr ⟨hrp, List.mem_cons_self ..⟩
          · exact Or.inl ha'
        · exact Or.inl ha
      · exact Or.inr ⟨h1, List.mem_cons_of_mem _ h2⟩

private theorem scatterAsc_spec : ∀ (ys : List Nat) (r0 : Nat) (xs : List Nat),
    xs.length = 12 → ys.Pairwise (· < ·) → (∀ q ∈ ys, r0 ≤ q ∧ q < 12 ∧ xs.getD q 0 = q) →
    (∀ t < r0, (applySwapsList (scatterAsc ys r0) xs).getD t 0 = xs.getD t 0) ∧
    (∀ j < ys.length, (applySwapsList (scatterAsc ys r0) xs).getD (r0 + j) 0 = ys.getD j 0)
  | [], _, xs, _, _, _ => ⟨fun _ _ => rfl, fun _ h => by simp at h⟩
  | p :: rest, r0, xs, hlen, hpw, hinv => by
      rcases List.pairwise_cons.mp hpw with ⟨hpr, hpw'⟩
      have hp := hinv p (List.mem_cons_self ..)
      simp only [scatterAsc]
      by_cases hrp : r0 < p
      · simp only [hrp, ↓reduceIte, applySwapsList, List.foldl_cons]
        have hlen' : (listSwap xs r0 p).length = 12 := by rw [listSwap_len]; exact hlen
        have hinv' : ∀ q ∈ rest, r0 + 1 ≤ q ∧ q < 12 ∧ (listSwap xs r0 p).getD q 0 = q := fun q hq => by
          have hqv := hinv q (List.mem_cons_of_mem _ hq); have hpq := hpr q hq
          refine ⟨by omega, hqv.2.1, ?_⟩
          rw [listSwap_getD xs (by omega) (by omega)]
          rw [ite_eq_right (by omega : q ≠ p), ite_eq_right (by omega : q ≠ r0)]; exact hqv.2.2
        obtain ⟨ih1, ih2⟩ := scatterAsc_spec rest (r0 + 1) (listSwap xs r0 p) hlen' hpw' hinv'
        refine ⟨fun t ht => ?_, fun j hj => ?_⟩
        · rw [← applySwapsList, ih1 t (by omega), listSwap_getD xs (by omega) (by omega)]
          rw [ite_eq_right (by omega : t ≠ p), ite_eq_right (by omega : t ≠ r0)]
        · cases j with
          | zero =>
              change (applySwapsList (scatterAsc rest (r0 + 1)) (listSwap xs r0 p)).getD r0 0 = p
              rw [ih1 r0 (by omega), listSwap_getD xs (by omega) (by omega)]
              rw [ite_eq_right (by omega : r0 ≠ p), ite_eq_left rfl]; exact hp.2.2
          | succ j' =>
              rw [show r0 + (j' + 1) = (r0 + 1) + j' by omega, ← applySwapsList]
              simpa using ih2 j' (by simp at hj; omega)
      · have hpe : r0 = p := by omega
        simp only [hrp, ↓reduceIte]
        have hinv' : ∀ q ∈ rest, r0 + 1 ≤ q ∧ q < 12 ∧ xs.getD q 0 = q := fun q hq => by
          have hqv := hinv q (List.mem_cons_of_mem _ hq); have hpq := hpr q hq
          exact ⟨by omega, hqv.2.1, hqv.2.2⟩
        obtain ⟨ih1, ih2⟩ := scatterAsc_spec rest (r0 + 1) xs hlen hpw' hinv'
        refine ⟨fun t ht => ih1 t (by omega), fun j hj => ?_⟩
        cases j with
        | zero =>
            change (applySwapsList (scatterAsc rest (r0 + 1)) xs).getD r0 0 = p
            rw [ih1 r0 (by omega), hpe]; exact hp.2.2
        | succ j' => rw [show r0 + (j' + 1) = (r0 + 1) + j' by omega]; simpa using ih2 j' (by simp at hj; omega)

private theorem evalMonoW_and4095 (p n m : Nat) : evalMonoW p n (m &&& 4095) = evalMonoW p n m := by
  unfold evalMonoW; refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < 2 ^ 12 := Finset.mem_range.mp ht
  have heq : ((t &&& (m &&& 4095)) == t) = ((t &&& m) == t) := by
    apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
    constructor
    · intro h b hb; have := h b hb; rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1
    · intro h b hb; rw [Nat.testBit_and, h b hb, show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Bool.true_and]
      have hbl : b < 12 := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht' (Nat.pow_le_pow_right (by omega : 0 < 2) (show 12 ≤ b by omega))); simp [this] at hb
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      have : ∀ x < 12, ((2 ^ 12 - 1) / 2 ^ x) % 2 = 1 := by decide
      exact this b hbl
  rw [heq]

theorem scatterSwaps_spec (loTgts : List Nat) (hpw : loTgts.Pairwise (· < ·)) (hlt : ∀ q ∈ loTgts, q < 12)
    (b_le : loTgts.length ≤ 12) {p n : Nat}
    (hp : p < 2 ^ (64 * 2 ^ loTgts.length)) (hn : n < 2 ^ (64 * 2 ^ loTgts.length))
    (hl : ∀ k < 2 ^ 12, laneGet p k < 2 ^ 32 ∧ laneGet n k < 2 ^ 32) :
    let sw := scatterSwaps loTgts
    let p' := applyResolvedSwaps (resolveSwaps12 sw) p
    let n' := applyResolvedSwaps (resolveSwaps12 sw) n
    p' < 2 ^ (64 * 2 ^ 12) ∧ n' < 2 ^ (64 * 2 ^ 12) ∧
    (∀ k < 2 ^ 12, laneGet p' k < 2 ^ 32 ∧ laneGet n' k < 2 ^ 32) ∧
    ∀ m : Nat, evalMonoW p' n' m = evalMonoW p n (compressBits loTgts m) := by
  have hsw_bd : ∀ q ∈ scatterSwaps loTgts, q.1 < q.2 ∧ q.2 < 12 := fun q hq => by
    rcases scatterSwapsAux_bd loTgts 0 [] q hq with h | ⟨h1, h2⟩; simp at h; exact ⟨h1, hlt q.2 h2⟩
  set tgt := applySwapsList (scatterSwaps loTgts).reverse (List.range 12)
  have htgt_len : tgt.length = 12 := by simp [tgt, applySwapsList_len]
  have hrev : applySwapsList (scatterSwaps loTgts) tgt = List.range 12 :=
    applySwapsList_rev_cancel _ _ (fun q hq => by have := hsw_bd q hq; simp; omega)
  have hsc := (scatterAsc_spec loTgts 0 (List.range 12) (by simp) hpw
    (fun q hq => ⟨Nat.zero_le _, hlt q hq, by simp [List.getD_eq_getElem?_getD, List.getElem?_range (hlt q hq)]⟩)).2
  have htgt_rev : (scatterSwaps loTgts).reverse = scatterAsc loTgts 0 := by
    simpa [scatterSwaps] using scatterSwapsAux_rev loTgts 0 []
  have hp12 : p < 2 ^ (64 * 2 ^ 12) := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) b_le)))
  have hn12 : n < 2 ^ (64 * 2 ^ 12) := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) b_le)))
  have hev0 := applySwaps_eval (scatterSwaps loTgts) tgt p n 0 (by omega) (by rw [htgt_len]; exact hsw_bd) hp12 hn12 hl
  refine ⟨hev0.1, hev0.2.1, hev0.2.2.1, fun m => ?_⟩
  have hevm := (applySwaps_eval (scatterSwaps loTgts) tgt p n m (by omega) (by rw [htgt_len]; exact hsw_bd) hp12 hn12 hl).2.2.2
  rw [hrev] at hevm
  have hcr : compressBits (List.range 12) m = m &&& 4095 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_compressBits, Nat.testBit_and, List.length_range]
    by_cases hk : k < 12
    · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_range hk, Option.getD_some]
      have : ∀ x < 12, Nat.testBit 4095 x = true := by decide
      simp [this k hk]
    · have : Nat.testBit 4095 k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 4095 < 2 ^ 12) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hk, this]
  rw [hcr, evalMonoW_and4095] at hevm; rw [hevm]
  unfold evalMonoW; refine Finset.sum_congr rfl fun t ht => ?_
  by_cases htb : t < 2 ^ loTgts.length
  · have hsub_eq : ((t &&& compressBits tgt m) == t) = ((t &&& compressBits loTgts m) == t) := by
      apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
      have hsame : ∀ k < loTgts.length, Nat.testBit (compressBits tgt m) k = Nat.testBit (compressBits loTgts m) k := fun k hk => by
        rw [testBit_compressBits, testBit_compressBits, ite_eq_left (by omega), ite_eq_left hk]
        have htk : tgt.getD k 0 = loTgts.getD k 0 := by
          have htk0 := hsc k hk; rw [Nat.zero_add] at htk0
          change (applySwapsList (scatterSwaps loTgts).reverse (List.range 12)).getD k 0 = loTgts.getD k 0
          rw [htgt_rev]; exact htk0
        exact congrArg (Nat.testBit m) htk
      constructor <;> intro h k hk
      · have hkl : k < loTgts.length := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le htb (Nat.pow_le_pow_right (by omega : 0 < 2) (show loTgts.length ≤ k by omega))); simp [this] at hk
        rw [← hsame k hkl]; exact h k hk
      · have hkl : k < loTgts.length := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le htb (Nat.pow_le_pow_right (by omega : 0 < 2) (show loTgts.length ≤ k by omega))); simp [this] at hk
        rw [hsame k hkl]; exact h k hk
    rw [hsub_eq]
  · rw [laneGet_zero_of_lt_pow hp (by omega), laneGet_zero_of_lt_pow hn (by omega)]; simp

private theorem compressBits_append (xs ys : List Nat) (m : Nat) :
    compressBits (xs ++ ys) m = compressBits xs m ||| (compressBits ys m <<< xs.length) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_compressBits, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_compressBits, testBit_compressBits, List.length_append]
  by_cases h1 : k < xs.length
  · simp [h1, show k < xs.length + ys.length by omega, show ¬ xs.length ≤ k by omega, List.getD_eq_getElem?_getD]
  · by_cases h2 : k - xs.length < ys.length
    · simp [h1, h2, show xs.length ≤ k by omega, show k < xs.length + ys.length by omega, List.getD_eq_getElem?_getD]
    · simp [h1, h2, show ¬ k < xs.length + ys.length by omega]

theorem sliceHiRec_spec (loTgts : List Nat) (hpw : loTgts.Pairwise (· < ·)) (hlt : ∀ q ∈ loTgts, q < 12) :
    ∀ (hiRev : List Nat) (curHi p n : Nat) (acc : List (Nat × Nat × Nat)),
      loTgts.length + hiRev.length ≤ 12 →
      p < 2 ^ (64 * 2 ^ (loTgts.length + hiRev.length)) →
      n < 2 ^ (64 * 2 ^ (loTgts.length + hiRev.length)) →
      (∀ k < 2 ^ 12, laneGet p k < 2 ^ 32 ∧ laneGet n k < 2 ^ 32) →
      let res := sliceHiRec (64 <<< (loTgts.length + hiRev.length)) (resolveSwaps12 (scatterSwaps loTgts)) hiRev curHi p n acc
      res.length ≤ 2 ^ hiRev.length + acc.length ∧
      (∀ e ∈ res, e ∈ acc ∨ (e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
        ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ 32 ∧ laneGet e.2.2 i < 2 ^ 32)) ∧
      ∀ m : Nat, evalWM res m = evalWM acc m +
        if (curHi &&& (m >>> 12)) == curHi then
          evalMonoW p n (compressBits loTgts m ||| (compressBits hiRev.reverse (m >>> 12) <<< loTgts.length))
        else 0
  | [], curHi, p, n, acc, hk, hp, hn, hl => by
      simp only [List.length_nil, Nat.add_zero] at hk hp hn ⊢
      simp only [sliceHiRec, List.reverse_nil, pow_zero]
      have hcb0 : compressBits [] (m := 0) = 0 := rfl
      by_cases hz : p = 0 ∧ n = 0
      · rcases hz with ⟨rfl, rfl⟩
        refine ⟨by simp, fun _ h => Or.inl h, fun m => ?_⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, evalMonoW, laneGet, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_self, ite_self, Finset.sum_const_zero, add_zero]
      · have hzf : (p == 0 && n == 0) = false := by cases a : (p == 0) <;> cases b : (n == 0) <;> simp_all
        simp only [hzf, Bool.false_eq_true, ↓reduceIte]
        have hsc := scatterSwaps_spec loTgts hpw hlt hk hp hn hl
        refine ⟨by simp, fun e he => by rcases List.mem_cons.mp he with rfl | h; exact Or.inr ⟨hsc.1, hsc.2.1, hsc.2.2.1⟩; exact Or.inl h, fun m => ?_⟩
        change (if (curHi &&& (m >>> 12)) == curHi then evalMonoW _ _ (m &&& 4095) else 0) + evalWM acc m = _
        rw [evalMonoW_and4095, hsc.2.2.2]
        simp only [compressBits, List.length_nil, List.range_zero, List.foldl_nil, Nat.zero_shiftLeft, Nat.or_zero]
        omega
  | h :: rest, curHi, p, n, acc, hk, hp, hn, hl => by
      simp only [List.length_cons, sliceHiRec] at hk hp hn ⊢
      by_cases hz : p = 0 ∧ n = 0
      · rcases hz with ⟨rfl, rfl⟩
        refine ⟨by simp, fun _ h => Or.inl h, fun m => ?_⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, evalMonoW, laneGet, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_self, ite_self, Finset.sum_const_zero, add_zero]
      · have hzf : (p == 0 && n == 0) = false := by cases a : (p == 0) <;> cases b : (n == 0) <;> simp_all
        simp only [hzf, Bool.false_eq_true, ↓reduceIte]
        set r := loTgts.length + rest.length
        have hhalf : (64 <<< (loTgts.length + (rest.length + 1))) >>> 1 = 64 <<< r := by
          simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_one, show loTgts.length + (rest.length + 1) = r + 1 by omega, Nat.pow_succ]
          omega
        have hpow_eq : 64 * 2 ^ (loTgts.length + (rest.length + 1)) = 64 * 2 ^ r + 64 * 2 ^ r := by
          rw [show loTgts.length + (rest.length + 1) = r + 1 by omega, Nat.pow_succ]; omega
        set pH := p >>> (64 <<< r); set nH := n >>> (64 <<< r)
        set pL := p &&& ((1 <<< (64 <<< r)) - 1); set nL := n &&& ((1 <<< (64 <<< r)) - 1)
        have hpH_lt : pH < 2 ^ (64 * 2 ^ r) := by
          dsimp only [pH]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← hpow_eq]; exact hp
        have hnH_lt : nH < 2 ^ (64 * 2 ^ r) := by
          dsimp only [nH]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← hpow_eq]; exact hn
        have hpL_lt : pL < 2 ^ (64 * 2 ^ r) := by
          dsimp only [pL]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hnL_lt : nL < 2 ^ (64 * 2 ^ r) := by
          dsimp only [nL]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hlaneL : ∀ x t, t < 2 ^ r → laneGet (x &&& ((1 <<< (64 <<< r)) - 1)) t = laneGet x t := fun x t ht => by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hkl : k < 64
          · rw [testBit_laneGet_eq _ t k hkl, testBit_laneGet_eq _ t k hkl, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq]
            have : Nat.testBit (x % 2 ^ (64 * 2 ^ r)) (64 * t + k) = Nat.testBit x (64 * t + k) := by
              rw [Nat.testBit_mod_two_pow]; simp [show 64 * t + k < 64 * 2 ^ r by omega]
            rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and] at this; exact this
          · simp [laneGet, laneMod, Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ k)))]
        have hlaneH : ∀ x t, laneGet (x >>> (64 <<< r)) t = laneGet x (2 ^ r + t) := fun x t => by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hkl : k < 64
          · rw [testBit_laneGet_eq _ t k hkl, testBit_laneGet_eq _ (2 ^ r + t) k hkl, Nat.testBit_shiftRight, Nat.shiftLeft_eq]
            congr 1; ring
          · simp [laneGet, laneMod, Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ k)))]
        have h2r_12 : 2 ^ r < 2 ^ 12 := Nat.pow_lt_pow_right (by omega) (by omega)
        have h2r1_12 : 2 ^ (r + 1) ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
        have hlH : ∀ k < 2 ^ 12, laneGet pH k < 2 ^ 32 ∧ laneGet nH k < 2 ^ 32 := fun k hk' => by
          by_cases hkr : k < 2 ^ r
          · rw [hlaneH, hlaneH]; exact hl (2 ^ r + k) (by rw [Nat.pow_succ] at h2r1_12; omega)
          · rw [laneGet_zero_of_lt_pow hpH_lt (by omega), laneGet_zero_of_lt_pow hnH_lt (by omega)]; exact ⟨by decide, by decide⟩
        have hlL : ∀ k < 2 ^ 12, laneGet pL k < 2 ^ 32 ∧ laneGet nL k < 2 ^ 32 := fun k hk' => by
          by_cases hkr : k < 2 ^ r
          · rw [hlaneL _ _ hkr, hlaneL _ _ hkr]; exact hl k hk'
          · rw [laneGet_zero_of_lt_pow hpL_lt (by omega), laneGet_zero_of_lt_pow hnL_lt (by omega)]; exact ⟨by decide, by decide⟩
        rw [hhalf]
        obtain ⟨ih1_len, ih1_mem, ih1_ev⟩ := sliceHiRec_spec loTgts hpw hlt rest (curHi ||| (1 <<< h)) pH nH acc (by omega) hpH_lt hnH_lt hlH
        obtain ⟨ih2_len, ih2_mem, ih2_ev⟩ := sliceHiRec_spec loTgts hpw hlt rest curHi pL nL _ (by omega) hpL_lt hnL_lt hlL
        refine ⟨by rw [Nat.pow_succ, Nat.mul_two, Nat.add_assoc]; exact Nat.le_trans ih2_len (Nat.add_le_add_left ih1_len _), fun e he => by rcases ih2_mem e he with h1 | h2; exact ih1_mem e h1; exact Or.inr h2, fun m => ?_⟩
        rw [ih2_ev m, ih1_ev m]
        have hor_sub : (((curHi ||| (1 <<< h)) &&& (m >>> 12)) == (curHi ||| (1 <<< h))) =
            (((curHi &&& (m >>> 12)) == curHi) && Nat.testBit (m >>> 12) h) := by
          apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, Bool.and_eq_true, testBit_sub_iff]
          constructor
          · intro hall; refine ⟨fun b hb => hall b (by simp [Nat.testBit_or, hb]),
              hall h (by simp [Nat.testBit_or, Nat.shiftLeft_eq])⟩
          · rintro ⟨hc, hh⟩ b hb; rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hb
            rcases hb with h1 | rfl; exact hc b h1; exact hh
        rw [hor_sub]
        by_cases hc : (curHi &&& (m >>> 12)) == curHi
        · simp only [hc, Bool.true_and, ↓reduceIte]
          set M := compressBits loTgts m ||| (compressBits rest.reverse (m >>> 12) <<< loTgts.length)
          have hM_lt : M < 2 ^ r := by
            apply lt_two_pow_of_testBit; intro k hk
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (compressBits_lt loTgts m) (Nat.pow_le_pow_right (by omega : 0 < 2) (show loTgts.length ≤ k by omega)))
            rw [h0, Bool.false_or]
            by_cases hkb : loTgts.length ≤ k
            · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (compressBits_lt rest.reverse (m >>> 12)) (Nat.pow_le_pow_right (by omega : 0 < 2) (show rest.reverse.length ≤ k - loTgts.length by rw [List.length_reverse]; omega)))
              simp [h1]
            · simp [hkb]
          have hrev_eq : compressBits loTgts m ||| (compressBits (h :: rest).reverse (m >>> 12) <<< loTgts.length) =
              if Nat.testBit (m >>> 12) h then M ||| (1 <<< r) else M := by
            rw [List.reverse_cons, compressBits_append, List.length_reverse]
            apply Nat.eq_of_testBit_eq; intro k
            have hcb1 : compressBits [h] (m >>> 12) = if Nat.testBit (m >>> 12) h then 1 else 0 := by simp [compressBits]
            rw [hcb1]
            cases hb : Nat.testBit (m >>> 12) h
            · simp [M]
            · have htb1 : ∀ n, Nat.testBit 1 n = decide (n = 0) := fun n => by
                cases n with | zero => rfl | succ m => simp [Nat.testBit_succ]
              simp only [↓reduceIte, M, Nat.testBit_or, Nat.testBit_shiftLeft, htb1]
              by_cases hkb : loTgts.length ≤ k
              · simp only [hkb, decide_true, Bool.true_and, Bool.or_assoc]
                congr 1; congr 1; apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
              · simp only [hkb, decide_false, Bool.false_and, Bool.or_false, show ¬ r ≤ k by omega]
          have hsplit_ev : ∀ (a b : Nat) (x y : Nat),
              a < 2 ^ (64 * 2 ^ (r + 1)) → b < 2 ^ (64 * 2 ^ (r + 1)) →
              evalMonoW a b x = ∑ t ∈ Finset.range (2 ^ (r + 1)), if (t &&& x) == t then (laneGet a t : Int) - (laneGet b t : Int) else 0 := fun a b x _ ha hb => by
            unfold evalMonoW
            refine (Finset.sum_subset (Finset.range_mono h2r1_12) fun t _ hnt => ?_).symm
            rw [Finset.mem_range] at hnt
            rw [laneGet_zero_of_lt_pow ha (by omega), laneGet_zero_of_lt_pow hb (by omega)]; simp
          have hsplit_r : ∀ (a b : Nat) (x : Nat),
              a < 2 ^ (64 * 2 ^ r) → b < 2 ^ (64 * 2 ^ r) →
              evalMonoW a b x = ∑ t ∈ Finset.range (2 ^ r), if (t &&& x) == t then (laneGet a t : Int) - (laneGet b t : Int) else 0 := fun a b x ha hb => by
            unfold evalMonoW
            refine (Finset.sum_subset (Finset.range_mono (by omega : 2 ^ r ≤ 2 ^ 12)) fun t _ hnt => ?_).symm
            rw [Finset.mem_range] at hnt
            rw [laneGet_zero_of_lt_pow ha (by omega), laneGet_zero_of_lt_pow hb (by omega)]; simp
          rw [hsplit_ev p n _ 0 (by rwa [show r + 1 = loTgts.length + (rest.length + 1) by omega])
            (by rwa [show r + 1 = loTgts.length + (rest.length + 1) by omega]),
            show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [Nat.pow_succ]; omega, Finset.sum_range_add,
            hsplit_r pL nL M hpL_lt hnL_lt, hsplit_r pH nH M hpH_lt hnH_lt, hrev_eq]
          cases hb : Nat.testBit (m >>> 12) h
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            have hs1 : (∑ t ∈ Finset.range (2 ^ r), if (t &&& M) == t then (laneGet pL t : Int) - (laneGet nL t : Int) else 0) =
                ∑ t ∈ Finset.range (2 ^ r), if (t &&& M) == t then (laneGet p t : Int) - (laneGet n t : Int) else 0 :=
              Finset.sum_congr rfl fun t ht => by rw [hlaneL p t (Finset.mem_range.mp ht), hlaneL n t (Finset.mem_range.mp ht)]
            have hs2 : (∑ t ∈ Finset.range (2 ^ r), if ((2 ^ r + t) &&& M) == 2 ^ r + t then (laneGet p (2 ^ r + t) : Int) - (laneGet n (2 ^ r + t) : Int) else 0) = 0 :=
              Finset.sum_eq_zero fun t ht => by
                have hf : (((2 ^ r + t) &&& M) == 2 ^ r + t) = false := by
                  cases hq : ((2 ^ r + t) &&& M) == 2 ^ r + t
                  · rfl
                  · exfalso; have := (testBit_sub_iff _ _).mp hq r (by rw [Nat.add_comm, show t + 2 ^ r = t ||| (1 <<< r) by rw [or_shiftLeft_eq_add (Finset.mem_range.mp ht), Nat.one_mul], Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp)
                    rw [Nat.testBit_lt_two_pow hM_lt] at this; exact Bool.false_ne_true this
                simp [hf]
            rw [hs1, hs2, add_zero]
          · simp only [↓reduceIte]
            have hs1 : (∑ t ∈ Finset.range (2 ^ r), if (t &&& M) == t then (laneGet pL t : Int) - (laneGet nL t : Int) else 0) =
                ∑ t ∈ Finset.range (2 ^ r), if (t &&& (M ||| (1 <<< r))) == t then (laneGet p t : Int) - (laneGet n t : Int) else 0 :=
              Finset.sum_congr rfl fun t ht => by
                have htr := Finset.mem_range.mp ht
                have heq : ((t &&& M) == t) = ((t &&& (M ||| (1 <<< r))) == t) := by
                  apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
                  constructor <;> intro ha b hbt
                  · simp [Nat.testBit_or, ha b hbt]
                  · have hbr : b < r := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le htr (Nat.pow_le_pow_right (by omega : 0 < 2) (show r ≤ b by omega))); simp [this] at hbt
                    have := ha b hbt; rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at this; simpa [show ¬ r = b by omega] using this
                rw [heq, hlaneL p t htr, hlaneL n t htr]
            have hs2 : (∑ t ∈ Finset.range (2 ^ r), if (t &&& M) == t then (laneGet pH t : Int) - (laneGet nH t : Int) else 0) =
                ∑ t ∈ Finset.range (2 ^ r), if ((2 ^ r + t) &&& (M ||| (1 <<< r))) == 2 ^ r + t then (laneGet p (2 ^ r + t) : Int) - (laneGet n (2 ^ r + t) : Int) else 0 :=
              Finset.sum_congr rfl fun t ht => by
                have htr := Finset.mem_range.mp ht
                have h2rt : 2 ^ r + t = t ||| (1 <<< r) := by
                  rw [or_shiftLeft_eq_add htr, Nat.one_mul, Nat.add_comm]
                have heq : ((t &&& M) == t) = (((2 ^ r + t) &&& (M ||| (1 <<< r))) == 2 ^ r + t) := by
                  rw [h2rt]; apply Bool.eq_iff_iff.mpr; rw [testBit_sub_iff, testBit_sub_iff]
                  constructor <;> intro ha b hbt
                  · rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbt ⊢
                    rcases hbt with h1 | rfl; exact Or.inl (ha b h1); exact Or.inr rfl
                  · have hbr : b < r := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le htr (Nat.pow_le_pow_right (by omega : 0 < 2) (show r ≤ b by omega))); simp [this] at hbt
                    have := ha b (by simp [Nat.testBit_or, hbt]); rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at this; simpa [show ¬ r = b by omega] using this
                rw [heq, hlaneH p t, hlaneH n t]
            rw [hs1, hs2]; omega
        · simp [hc]

private theorem pairwise_lt_filter_split (K : Nat) : ∀ (xs : List Nat), xs.Pairwise (· < ·) →
    xs = xs.filter (· < K) ++ xs.filter (· ≥ K)
  | [], _ => rfl
  | x :: r, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hxr, hr⟩
      simp only [List.filter_cons, decide_eq_true_eq]
      by_cases hx : x < K
      · simp only [hx, ↓reduceIte, show ¬ x ≥ K by omega, List.cons_append]
        congr 1; exact pairwise_lt_filter_split K r hr
      · have hall_ge : r.filter (· < K) = [] := List.filter_eq_nil_iff.mpr fun y hy => by
          have := hxr y hy; simp [show ¬ y < K by omega]
        simp only [show ¬ x < K by omega, show x ≥ K by omega, ↓reduceIte, hall_ge, List.nil_append]
        congr 1
        have hall_t : r.filter (· ≥ K) = r := List.filter_eq_self.mpr fun y hy => by
          have := hxr y hy; simp [show y ≥ K by omega]
        rw [hall_t]

theorem sideToWM_sound (tgtBits : List Nat) (tPos tNeg : Nat)
    (hnd : tgtBits.Nodup) (hk : tgtBits.length ≤ 12)
    (hp : tPos < 2 ^ (64 * 2 ^ tgtBits.length)) (hn : tNeg < 2 ^ (64 * 2 ^ tgtBits.length))
    (hl : ∀ i < 2 ^ 12, laneGet tPos i < 2 ^ 32 ∧ laneGet tNeg i < 2 ^ 32) :
    let wm := sideToWM tgtBits tPos tNeg
    wm.length ≤ 2 ^ tgtBits.length ∧
    (∀ e ∈ wm, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
      ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ 32 ∧ laneGet e.2.2 i < 2 ^ 32) ∧
    ∀ m : Nat, evalWM wm m = evalMonoW tPos tNeg (compressBits tgtBits m) := by
  obtain ⟨hs_eq, hs_bd, hs_pw⟩ := selSortSwaps_spec tgtBits hnd
  set sr := selSortSwaps tgtBits
  have hp12 : tPos < 2 ^ (64 * 2 ^ 12) := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) hk)))
  have hn12 : tNeg < 2 ^ (64 * 2 ^ 12) := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) hk)))
  set p1 := applyResolvedSwaps (resolveSwaps12 sr.2) tPos
  set n1 := applyResolvedSwaps (resolveSwaps12 sr.2) tNeg
  have hp1_k : p1 < 2 ^ (64 * 2 ^ tgtBits.length) := applySwaps_lt_k sr.2 tgtBits.length tPos hk hs_bd hp
  have hn1_k : n1 < 2 ^ (64 * 2 ^ tgtBits.length) := applySwaps_lt_k sr.2 tgtBits.length tNeg hk hs_bd hn
  have hl1 := (applySwaps_eval sr.2 tgtBits tPos tNeg 0 hk hs_bd hp12 hn12 hl).2.2.1
  set loTgts := sr.1.filter (· < 12)
  set hiRaw := sr.1.filter (· ≥ 12)
  set hiTgts := hiRaw.map (· - 12)
  have hsp : sr.1 = loTgts ++ hiRaw := pairwise_lt_filter_split 12 sr.1 hs_pw
  have hlen_sr : sr.1.length = tgtBits.length := by rw [hs_eq, applySwapsList_len]
  have hlen_eq : loTgts.length + hiTgts.reverse.length = tgtBits.length := by
    have := congrArg List.length hsp; simp only [List.length_append, hlen_sr] at this
    simp [hiTgts, this]
  have hlo_pw : loTgts.Pairwise (· < ·) := hs_pw.filter _
  have hlo_lt : ∀ q ∈ loTgts, q < 12 := fun q hq => by simp [loTgts] at hq; exact hq.2
  have hsl := sliceHiRec_spec loTgts hlo_pw hlo_lt hiTgts.reverse 0 p1 n1 []
    (by omega) (by rwa [hlen_eq]) (by rwa [hlen_eq]) hl1
  unfold sideToWM; dsimp only
  rw [show tgtBits.length = loTgts.length + hiTgts.reverse.length from hlen_eq.symm]
  refine ⟨by have := hsl.1; simp only [List.length_nil, Nat.add_zero] at this; exact le_trans this (Nat.pow_le_pow_right (by omega) (by omega)),
    fun e he => by rcases hsl.2.1 e he with h | h; simp at h; exact h, fun m => ?_⟩
  rw [hsl.2.2 m, List.reverse_reverse]
  simp only [evalWM, List.map_nil, List.sum_nil, Nat.zero_and, beq_self_eq_true, ↓reduceIte, zero_add]
  have hcb_hi : compressBits hiTgts (m >>> 12) = compressBits hiRaw m := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_compressBits, testBit_compressBits]; simp only [hiTgts, List.length_map]
    by_cases hkr : k < hiRaw.length
    · rw [ite_eq_left hkr, ite_eq_left hkr, Nat.testBit_shiftRight, list_getD_eq_getElem _ _ (by simp; exact hkr),
        list_getD_eq_getElem _ _ hkr, List.getElem_map]
      have hge : 12 ≤ hiRaw[k] := by have h' := List.getElem_mem hkr; dsimp only [hiRaw] at h'; rw [List.mem_filter] at h'; exact of_decide_eq_true h'.2
      congr 1; omega
    · simp [hkr]
  rw [hcb_hi, ← compressBits_append, ← hsp, hs_eq]
  exact (applySwaps_eval sr.2 tgtBits tPos tNeg m hk hs_bd hp12 hn12 hl).2.2.2

end C100a
