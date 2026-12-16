module

public import C100a.SwarProbeSound
import Mathlib.Tactic

/-!
# End-to-End Shard Soundness Bridge for `C_100a v2.1`

Proves:
- `checkWMSum_sound`
- `sideToWM_sound` & `checkAggShard_sound`
- `checkSwarShard12_sound`
- `checkBridgeShard_sound`
-/

@[expose] public section

namespace C100a

theorem lt_two_pow_of_testBit : ∀ {x n : Nat}, (∀ k ≥ n, Nat.testBit x k = false) → x < 2 ^ n
  | x, 0, h => by
      simp only [pow_zero]
      have hx0 : x = 0 := Nat.eq_of_testBit_eq fun k => by rw [Nat.zero_testBit]; exact h k (Nat.zero_le k)
      omega
  | x, n + 1, h => by
      have ih := lt_two_pow_of_testBit (x := x / 2) (n := n) fun k hk => by
        have := h (k + 1) (by omega)
        rwa [Nat.testBit_succ] at this
      rw [Nat.pow_succ]; omega

theorem list_getD_eq_getElem {α : Type*} (xs : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by simp [List.getD_eq_getElem?_getD, hi]

/-! ## 1. Mixed-Bound `wmSumLt` & `checkWMSum_sound` -/

theorem wmSumLt_add_of {B1 B2 : Nat} {xs ys : List (Nat × Nat × Nat)}
    (h1 : wmSumLt B1 xs) (h2 : wmSumLt B2 ys) (hB : B1 + B2 ≤ 2 ^ 64) :
    wmSumLt (2 ^ 64) (xs ++ ys) :=
  ⟨fun e he => by rcases List.mem_append.mp he with a | b; exact h1.1 e a; exact h2.1 e b,
   fun k => by rw [wmCoeffP_append, wmCoeffN_append]; have := h1.2 k; have := h2.2 k; omega⟩

theorem wmSumLt_of_each_gen {B M : Nat} {wm : List (Nat × Nat × Nat)}
    (he : ∀ e ∈ wm, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
      ∀ i < 2 ^ 12, laneGet e.2.1 i < B ∧ laneGet e.2.2 i < B)
    (hlen : wm.length * B ≤ M) (hM : 0 < M) : wmSumLt M wm := by
  refine ⟨fun e h => ⟨(he e h).1, (he e h).2.1⟩, fun k => ?_⟩
  have haux : ∀ (xs : List (Nat × Nat × Nat)),
      (∀ e ∈ xs, ∀ i < 2 ^ 12, laneGet e.2.1 i < B ∧ laneGet e.2.2 i < B) →
      (xs = [] → wmCoeffP xs k = 0 ∧ wmCoeffN xs k = 0) ∧
      (xs ≠ [] → wmCoeffP xs k < xs.length * B ∧ wmCoeffN xs k < xs.length * B) := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨fun _ => by simp [wmCoeffP, wmCoeffN], fun h => absurd rfl h⟩
    | cons e r ih =>
        intro hx; refine ⟨fun h => by simp at h, fun _ => ?_⟩
        have hi4 : k &&& 4095 < 2 ^ 12 := by rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have h1 := hx e (List.mem_cons_self ..) _ hi4
        have h2 := ih (fun x h => hx x (List.mem_cons_of_mem _ h))
        simp only [wmCoeffP, wmCoeffN, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        cases r with
        | nil =>
            obtain ⟨hr1, hr2⟩ := h2.1 rfl
            simp only [List.length_nil, Nat.zero_mul, wmCoeffP, wmCoeffN] at hr1 hr2 ⊢
            refine ⟨?_, ?_⟩ <;> split_ifs <;> omega
        | cons _ _ =>
            obtain ⟨hr1, hr2⟩ := h2.2 (by simp)
            simp only [wmCoeffP, wmCoeffN] at hr1 hr2 ⊢
            refine ⟨?_, ?_⟩ <;> split_ifs <;> omega
  have h0 := haux wm (fun e h => (he e h).2.2)
  cases wm with
  | nil => have := h0.1 rfl; omega
  | cons _ _ => have := h0.2 (by simp); omega

theorem wmOk_of_topMask {bits : Nat} (hb : bits ≤ 64) {wm : List (Nat × Nat × Nat)}
    (h : wm.all (fun e => allLanesLtMask12 (repLane2 ((1 <<< 64) - (1 <<< bits)) 12) e.2.1 &&
                          allLanesLtMask12 (repLane2 ((1 <<< 64) - (1 <<< bits)) 12) e.2.2) = true) :
    ∀ e ∈ wm, e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
      ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ bits ∧ laneGet e.2.2 i < 2 ^ bits := by
  intro e he
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true] at h1
  have hp := allLanesLtMask12_sound hb h1.1
  have hn := allLanesLtMask12_sound hb h1.2
  exact ⟨hp.1, hn.1, fun i hi => ⟨hp.2 i hi, hn.2 i hi⟩⟩

theorem checkWMSum_sound (srcs : List (List (Nat × List (Nat × Nat)))) (tgt : List (Nat × List (Nat × Nat)))
    (hok : checkWMSum srcs tgt = true)
    (hlen : (tgt.length + (srcs.map List.length).sum) ≤ 65536) :
    ∀ k, wmCoeff (unpackWMSparse tgt) k = (srcs.map fun s => wmCoeff (unpackWMSparse s) k).sum := by
  unfold checkWMSum at hok; simp only [Bool.and_eq_true] at hok
  have hlen_u : ∀ s, (unpackWMSparse s).length = s.length := fun s => by induction s <;> simp [unpackWMSparse, *]
  have hlen_n : ∀ s, (unpackWMSparseNeg s).length = s.length := fun s => by induction s <;> simp [unpackWMSparseNeg, *]
  have hall : ∀ e ∈ (unpackWMSparseNeg tgt :: srcs.map unpackWMSparse).flatten,
      e.2.1 < 2 ^ (64 * 2 ^ 12) ∧ e.2.2 < 2 ^ (64 * 2 ^ 12) ∧
      ∀ i < 2 ^ 12, laneGet e.2.1 i < 2 ^ 48 ∧ laneGet e.2.2 i < 2 ^ 48 := by
    intro e he
    simp only [List.flatten_cons, List.mem_append, List.mem_flatten, List.mem_map] at he
    rcases he with ht | ⟨s', ⟨s, hs, rfl⟩, he'⟩
    · exact wmOk_of_topMask (bits := 48) (by omega) hok.1.2 e ht
    · exact wmOk_of_topMask (bits := 48) (by omega) (List.all_eq_true.mp hok.1.1 (unpackWMSparse s) (List.mem_map_of_mem hs)) e he'
  have hfl_len : (unpackWMSparseNeg tgt :: srcs.map unpackWMSparse).flatten.length ≤ 65536 := by
    simp only [List.flatten_cons, List.length_append, hlen_n, List.length_flatten, List.map_map]
    have : List.length ∘ unpackWMSparse = List.length := by funext s; exact hlen_u s
    rw [this]; exact hlen
  have hlt := wmSumLt_of_each_gen hall (M := 2 ^ 64) (by
    have : 65536 * 2 ^ 48 = 2 ^ 64 := by decide
    have := Nat.mul_le_mul_right (2 ^ 48) hfl_len; omega) (by decide)
  obtain ⟨hmc, _⟩ := mergeAllWM_sound _ hlt
  intro k
  have hz := checkWMZero_sound _ hok.2 k
  have heq : wmCoeff (mergeAllWM (unpackWMSparseNeg tgt :: srcs.map unpackWMSparse)) k =
      wmCoeff (unpackWMSparseNeg tgt :: srcs.map unpackWMSparse).flatten k := by
    simp only [wmCoeff, (hmc k).1, (hmc k).2]
  rw [heq, wmCoeff_flatten, List.map_cons, List.sum_cons, unpackWMSparseNeg_coeff, List.map_map] at hz
  have : (fun s => wmCoeff s k) ∘ unpackWMSparse = fun s => wmCoeff (unpackWMSparse s) k := rfl
  rw [this] at hz; omega

/-! ## 2. Delta-Swap & `sideToWM_sound` -/

def applySwapsList (sw : List (Nat × Nat)) (xs : List Nat) : List Nat :=
  sw.foldl (fun acc p => listSwap acc p.1 p.2) xs

def compressBits (tgt : List Nat) (m : Nat) : Nat :=
  (List.range tgt.length).foldl (fun acc r => if Nat.testBit m (tgt.getD r 0) then acc ||| (1 <<< r) else acc) 0

theorem listSwap_len (xs : List Nat) (i j : Nat) : (listSwap xs i j).length = xs.length := by
  simp [listSwap]

theorem listSwap_getD (xs : List Nat) {i j k : Nat} (hi : i < xs.length) (hj : j < xs.length) :
    (listSwap xs i j).getD k 0 =
      if k = j then xs.getD i 0 else if k = i then xs.getD j 0 else xs.getD k 0 := by
  unfold listSwap
  have h1 : (xs.set i (xs.getD j 0)).length = xs.length := by simp
  by_cases hkj : k = j
  · subst hkj; simp [List.getD_eq_getElem?_getD, hj]
  · simp only [hkj, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkj)]
    by_cases hki : k = i
    · subst hki; simp [hi]
    · simp [hki, List.getElem?_set_ne (Ne.symm hki)]

private theorem testBit_compressBits_aux (tgt : List Nat) (m : Nat) :
    ∀ (n acc : Nat) (k : Nat),
      Nat.testBit ((List.range n).foldl (fun a r => if Nat.testBit m (tgt.getD r 0) then a ||| (1 <<< r) else a) acc) k =
        (if k < n then (Nat.testBit m (tgt.getD k 0) || Nat.testBit acc k) else Nat.testBit acc k)
  | 0, acc, k => by simp
  | n + 1, acc, k => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hn : Nat.testBit m (tgt.getD n 0) = true
      · simp only [hn, ↓reduceIte]
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, testBit_compressBits_aux tgt m n acc k]
        by_cases hkn : k < n
        · simp only [show k < n + 1 by omega, show ¬ n = k by omega, decide_false, Bool.or_false, ↓reduceIte, hkn]
        · by_cases hke : k = n
          · subst hke; simp only [lt_irrefl, Nat.lt_succ_self, decide_true, Bool.or_true, ↓reduceIte, hn, Bool.true_or]
          · simp only [show ¬ k < n + 1 by omega, show ¬ n = k by omega, decide_false, Bool.or_false, ↓reduceIte, hkn]
      · simp only [Bool.eq_false_iff.mpr hn, Bool.false_eq_true, ↓reduceIte]
        rw [testBit_compressBits_aux tgt m n acc k]
        by_cases hkn : k < n
        · simp only [show k < n + 1 by omega, ↓reduceIte, hkn]
        · by_cases hke : k = n
          · subst hke; have hnf : Nat.testBit m (tgt.getD k 0) = false := Bool.eq_false_iff.mpr hn
            simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, hnf, Bool.false_or]
          · simp only [show ¬ k < n + 1 by omega, ↓reduceIte, hkn]

theorem testBit_compressBits (tgt : List Nat) (m k : Nat) :
    Nat.testBit (compressBits tgt m) k = if k < tgt.length then Nat.testBit m (tgt.getD k 0) else false := by
  unfold compressBits; rw [testBit_compressBits_aux]; simp

theorem compressBits_lt (tgt : List Nat) (m : Nat) : compressBits tgt m < 2 ^ tgt.length := by
  apply lt_two_pow_of_testBit; intro k hk; rw [testBit_compressBits]; simp [show ¬ k < tgt.length by omega]

private theorem swapBitsNat_invol {i j m : Nat} (hij : i ≠ j) :
    swapBitsNat i j (swapBitsNat i j m) = m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_swapBitsNat hij, testBit_swapBitsNat hij, testBit_swapBitsNat hij, testBit_swapBitsNat hij]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all [Ne.symm]

private theorem swapBitsNat_sub {i j t m : Nat} (hij : i ≠ j) :
    ((swapBitsNat i j t &&& swapBitsNat i j m) == swapBitsNat i j t) = ((t &&& m) == t) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor
  · intro heq; apply Nat.eq_of_testBit_eq; intro k
    have h1 := congrArg (fun z => Nat.testBit z (swapBitsNat i j (0))) heq
    clear h1
    by_cases hki : k = i
    · subst hki; have h1 := congrArg (fun z => Nat.testBit z j) heq
      rw [Nat.testBit_and, testBit_swapBitsNat hij, testBit_swapBitsNat hij] at h1
      simp only [show ¬ j = k by omega, ↓reduceIte] at h1; rw [Nat.testBit_and]; exact h1
    · by_cases hkj : k = j
      · subst hkj; have h1 := congrArg (fun z => Nat.testBit z i) heq
        rw [Nat.testBit_and, testBit_swapBitsNat hij, testBit_swapBitsNat hij] at h1
        simp only [↓reduceIte] at h1; rw [Nat.testBit_and]; exact h1
      · have h1 := congrArg (fun z => Nat.testBit z k) heq
        rw [Nat.testBit_and, testBit_swapBitsNat hij, testBit_swapBitsNat hij] at h1
        simp only [hki, hkj, ↓reduceIte] at h1; rw [Nat.testBit_and]; exact h1
  · intro heq; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, testBit_swapBitsNat hij, testBit_swapBitsNat hij]
    by_cases h1 : k = i
    · simp only [h1, ↓reduceIte]; have h0 := congrArg (fun z => Nat.testBit z j) heq; rwa [Nat.testBit_and] at h0
    · by_cases h2 : k = j
      · simp only [h2, Ne.symm hij, ↓reduceIte]; have h0 := congrArg (fun z => Nat.testBit z i) heq; rwa [Nat.testBit_and] at h0
      · simp only [h1, h2, ↓reduceIte]; have h0 := congrArg (fun z => Nat.testBit z k) heq; rwa [Nat.testBit_and] at h0

theorem evalMonoW_dswap {i j p n m : Nat} (hij : i < j) (hj : j < 12)
    (hp : p < 2 ^ (64 * 2 ^ 12)) (hn : n < 2 ^ (64 * 2 ^ 12)) :
    evalMonoW (dswapW (m10Pair12 i j) (dPair12 i j) p) (dswapW (m10Pair12 i j) (dPair12 i j) n) (swapBitsNat i j m) =
    evalMonoW p n m := by
  have hsp := dswapW_spec hij hj hp; have hsn := dswapW_spec hij hj hn
  unfold evalMonoW
  refine Finset.sum_nbij (swapBitsNat i j) (fun t ht => Finset.mem_range.mpr (swapBitsNat_lt (by omega) hj (Finset.mem_range.mp ht)))
    (fun a _ b _ h => by have := congrArg (swapBitsNat i j) h; rwa [swapBitsNat_invol (by omega), swapBitsNat_invol (by omega)] at this)
    (fun b hb => ⟨swapBitsNat i j b, Finset.mem_range.mpr (swapBitsNat_lt (by omega) hj (Finset.mem_range.mp hb)), swapBitsNat_invol (by omega)⟩)
    (fun t ht => by
      have ht' := Finset.mem_range.mp ht
      rw [hsp.2 t ht', hsn.2 t ht', ← swapBitsNat_sub (by omega : i ≠ j), swapBitsNat_invol (by omega)])

theorem applySwaps_eval : ∀ (sw : List (Nat × Nat)) (tgt : List Nat) (p n m : Nat),
    tgt.length ≤ 12 → (∀ q ∈ sw, q.1 < q.2 ∧ q.2 < tgt.length) →
    p < 2 ^ (64 * 2 ^ 12) → n < 2 ^ (64 * 2 ^ 12) →
    (∀ k < 2 ^ 12, laneGet p k < 2 ^ 32 ∧ laneGet n k < 2 ^ 32) →
    let p' := applyResolvedSwaps (resolveSwaps12 sw) p
    let n' := applyResolvedSwaps (resolveSwaps12 sw) n
    p' < 2 ^ (64 * 2 ^ 12) ∧ n' < 2 ^ (64 * 2 ^ 12) ∧
    (∀ k < 2 ^ 12, laneGet p' k < 2 ^ 32 ∧ laneGet n' k < 2 ^ 32) ∧
    evalMonoW p' n' (compressBits (applySwapsList sw tgt) m) = evalMonoW p n (compressBits tgt m)
  | [], tgt, p, n, m, _, _, hp, hn, hlt => ⟨hp, hn, hlt, rfl⟩
  | (i, j) :: r, tgt, p, n, m, hlen, hsw, hp, hn, hlt => by
      have hij : i < j ∧ j < tgt.length := hsw (i, j) (List.mem_cons_self ..)
      have hj12 : j < 12 := by omega
      have hsp := dswapW_spec hij.1 hj12 hp
      have hsn := dswapW_spec hij.1 hj12 hn
      have hcmp : compressBits (listSwap tgt i j) m = swapBitsNat i j (compressBits tgt m) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [testBit_compressBits, testBit_swapBitsNat (by omega), testBit_compressBits,
          testBit_compressBits, testBit_compressBits, listSwap_len]
        by_cases hk : k < tgt.length
        · rw [listSwap_getD tgt (by omega) hij.2]
          by_cases h1 : k = i <;> by_cases h2 : k = j
          · omega
          · subst h1; simp only [↓reduceIte, show ¬ k = j by omega, show k < tgt.length by omega, hij.2]
          · subst h2; simp only [↓reduceIte, show ¬ k = i by omega, show i < tgt.length by omega, hij.2]
          · simp only [h1, h2, ↓reduceIte, hk]
        · simp [hk, show ¬ k = i by omega, show ¬ k = j by omega]
      have hdp : dswapPair12 i j = (m10Pair12 i j, dPair12 i j) := dswapPair12_eq hij.1 hj12
      simp only [resolveSwaps12, applyResolvedSwaps, hdp, applySwapsList, List.foldl_cons]
      obtain ⟨hp', hn', hlt', hev⟩ := applySwaps_eval r (listSwap tgt i j)
        (dswapW (m10Pair12 i j) (dPair12 i j) p) (dswapW (m10Pair12 i j) (dPair12 i j) n) m
        (by rw [listSwap_len]; exact hlen)
        (fun q hq => by rw [listSwap_len]; exact hsw q (List.mem_cons_of_mem _ hq))
        hsp.1 hsn.1 (fun k hk => by rw [hsp.2 k hk, hsn.2 k hk]; exact hlt _ (swapBitsNat_lt (by omega) hj12 hk))
      refine ⟨hp', hn', hlt', hev.trans ?_⟩
      rw [hcmp]; exact evalMonoW_dswap hij.1 hj12 hp hn

theorem applySwaps_lt_k : ∀ (sw : List (Nat × Nat)) (k x : Nat),
    k ≤ 12 → (∀ q ∈ sw, q.1 < q.2 ∧ q.2 < k) → x < 2 ^ (64 * 2 ^ k) →
    applyResolvedSwaps (resolveSwaps12 sw) x < 2 ^ (64 * 2 ^ k)
  | [], _, _, _, _, hx => hx
  | (i, j) :: r, k, x, hk12, hsw, hx => by
      have hij := hsw (i, j) (List.mem_cons_self ..)
      have hx12 : x < 2 ^ (64 * 2 ^ 12) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega : 0 < 2) hk12)))
      have hs := dswapW_spec hij.1 (by omega) hx12
      have hxk : dswapW (m10Pair12 i j) (dPair12 i j) x < 2 ^ (64 * 2 ^ k) := by
        apply lt_two_pow_of_testBit; intro pos hpos
        by_cases h12 : pos < 64 * 2 ^ 12
        · have hdiv : pos / 64 < 2 ^ 12 := by omega
          have hmod : pos % 64 < 64 := Nat.mod_lt _ (by omega)
          rw [show pos = 64 * (pos / 64) + pos % 64 by omega, ← testBit_laneGet_eq _ _ _ hmod, hs.2 _ hdiv, testBit_laneGet_eq _ _ _ hmod]
          have hsw_ge : 2 ^ k ≤ swapBitsNat i j (pos / 64) := by
            by_contra hlt; push Not at hlt
            have hge_k : 2 ^ k ≤ pos / 64 := by omega
            have hinv : pos / 64 < 2 ^ k := by
              rw [← swapBitsNat_invol (i := i) (j := j) (by omega) (m := pos / 64)]
              apply lt_two_pow_of_testBit; intro b hb
              rw [testBit_swapBitsNat (by omega)]
              simp only [show ¬ b = i by omega, show ¬ b = j by omega, ↓reduceIte]
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 0 < 2) hb))
            omega
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 0 < 2) (show 64 * 2 ^ k ≤ 64 * swapBitsNat i j (pos / 64) + pos % 64 by omega)))
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hs.1 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
      simp only [resolveSwaps12, applyResolvedSwaps, dswapPair12_eq hij.1 (by omega)]
      exact applySwaps_lt_k r k _ hk12 (fun q hq => hsw q (List.mem_cons_of_mem _ hq)) hxk

theorem selSortSwaps_spec (xs : List Nat) (hnd : xs.Nodup) :
    let sr := selSortSwaps xs
    sr.1 = applySwapsList sr.2 xs ∧
    (∀ q ∈ sr.2, q.1 < q.2 ∧ q.2 < xs.length) ∧
    sr.1.Pairwise (· < ·) := by
  have hmin : ∀ (ys : List Nat) (curI bestI bestV : Nat),
      bestI < curI + ys.length →
      (∀ t < ys.length, bestV ≤ ys.getD t 0 → True) →
      let r := minIdxFrom ys curI bestI bestV
      (r = bestI ∨ (curI ≤ r ∧ r < curI + ys.length)) := by
    intro ys; induction ys with
    | nil => intro curI bestI bestV _ _; left; rfl
    | cons y rest ih =>
        intro curI bestI bestV hb _
        simp only [minIdxFrom]
        split_ifs
        · rcases ih (curI + 1) curI y (by omega) (fun _ _ _ => trivial) with h | h
          · right; rw [h]; simp only [List.length_cons]; omega
          · right; simp at h ⊢; omega
        · rcases ih (curI + 1) bestI bestV (by simp at hb ⊢; omega) (fun _ _ _ => trivial) with h | h
          · left; exact h
          · right; simp at h ⊢; omega
  have hmin_le : ∀ (ys : List Nat) (curI bestI bestV : Nat) (arr : List Nat),
      (∀ t < ys.length, arr.getD (curI + t) 0 = ys.getD t 0) →
      arr.getD bestI 0 = bestV →
      arr.getD (minIdxFrom ys curI bestI bestV) 0 ≤ bestV ∧
      ∀ t < ys.length, arr.getD (minIdxFrom ys curI bestI bestV) 0 ≤ ys.getD t 0 := by
    intro ys; induction ys with
    | nil => intro _ _ _ _ _ hb; exact ⟨hb.le, fun _ h => by simp at h⟩
    | cons y rest ih =>
        intro curI bestI bestV arr harr hb
        simp only [minIdxFrom]
        have hy : arr.getD curI 0 = y := by simpa using harr 0 (by simp)
        have hrest : ∀ t < rest.length, arr.getD (curI + 1 + t) 0 = rest.getD t 0 := fun t ht => by
          simpa [Nat.add_assoc, Nat.add_comm 1 t] using harr (t + 1) (by simp; omega)
        split_ifs with hlt
        · obtain ⟨h1, h2⟩ := ih (curI + 1) curI y arr hrest hy
          refine ⟨by omega, fun t ht => ?_⟩
          cases t with
          | zero => simpa using h1
          | succ t' => exact h2 t' (by simp at ht; omega)
        · obtain ⟨h1, h2⟩ := ih (curI + 1) bestI bestV arr hrest hb
          refine ⟨h1, fun t ht => ?_⟩
          cases t with
          | zero => simp only [List.getD_cons_zero]; omega
          | succ t' => exact h2 t' (by simp at ht; omega)
  have haux : ∀ (rem : Nat) (cur : List Nat) (acc : List (Nat × Nat)),
      rem ≤ cur.length → cur.Perm xs →
      (∀ q ∈ acc, q.1 < q.2 ∧ q.2 < cur.length) →
      (∀ a b, a < cur.length - rem → a < b → b < cur.length → cur.getD a 0 < cur.getD b 0) →
      let res := selSortAux rem cur acc
      res.1 = applySwapsList (res.2.drop acc.length) cur ∧
      res.2.take acc.length = acc.reverse ∧
      (∀ q ∈ res.2, q.1 < q.2 ∧ q.2 < cur.length) ∧
      (∀ a b, a < b → b < cur.length → res.1.getD a 0 < res.1.getD b 0) ∧
      res.1.length = cur.length := by
    intro rem; induction rem with
    | zero =>
        intro cur acc _ _ hacc hord
        simp only [selSortAux]
        refine ⟨?_, ?_, fun q hq => hacc q (List.mem_reverse.mp hq), fun a b hab hb => hord a b (by omega) hab hb, trivial⟩
        · rw [List.drop_of_length_le (by simp)]; rfl
        · rw [List.take_of_length_le (by simp)]
    | succ rem ih =>
        intro cur acc hrem hperm hacc hord
        simp only [selSortAux]
        set i := cur.length - (rem + 1)
        have hi : i < cur.length := by omega
        set j := minIdxFrom (cur.drop i) i i (cur.getD i 0)
        have hj_bd : j = i ∨ (i ≤ j ∧ j < cur.length) := by
          have := hmin (cur.drop i) i i (cur.getD i 0) (by simp; omega) (fun _ _ _ => trivial)
          simpa [j, List.length_drop, show i + (cur.length - i) = cur.length by omega] using this
        have hj : j < cur.length := by rcases hj_bd with h | h <;> omega
        have hj_min := hmin_le (cur.drop i) i i (cur.getD i 0) cur
          (fun t ht => by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]) rfl
        have hcur_nd : cur.Nodup := hperm.nodup_iff.mpr hnd
        have hperm_swap : (listSwap cur i j).Perm cur := by
          have hnd_sw : (listSwap cur i j).Nodup := by
            rw [List.nodup_iff_injective_getElem]
            intro a b heq
            have ha : a.val < cur.length := by rw [← listSwap_len cur i j]; exact a.isLt
            have hb : b.val < cur.length := by rw [← listSwap_len cur i j]; exact b.isLt
            have h1 := listSwap_getD cur (k := a.val) hi hj
            have h2 := listSwap_getD cur (k := b.val) hi hj
            have heq' : (listSwap cur i j).getD a.val 0 = (listSwap cur i j).getD b.val 0 := by
              rw [list_getD_eq_getElem (listSwap cur i j) 0 a.isLt, list_getD_eq_getElem (listSwap cur i j) 0 b.isLt]; exact heq
            rw [h1, h2] at heq'
            apply Fin.ext
            simp only [list_getD_eq_getElem cur 0 hi, list_getD_eq_getElem cur 0 hj, list_getD_eq_getElem cur 0 ha, list_getD_eq_getElem cur 0 hb] at heq'
            split_ifs at heq' <;> (have := (List.Nodup.getElem_inj_iff hcur_nd).mp heq'; omega)
          rw [List.perm_ext_iff_of_nodup hnd_sw hcur_nd]
          intro x; constructor
          · intro hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
            have hk' : k < cur.length := by rw [← listSwap_len cur i j]; exact hk
            rw [← list_getD_eq_getElem _ 0 hk, listSwap_getD cur hi hj]
            split_ifs <;> (rw [list_getD_eq_getElem _ 0 (by omega)]; exact List.getElem_mem _)
          · intro hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
            by_cases hki : k = i
            · rw [show cur[k] = (listSwap cur i j)[j]'(by rw [listSwap_len]; exact hj) by
                rw [← list_getD_eq_getElem (listSwap cur i j) 0 (by rw [listSwap_len]; exact hj), listSwap_getD cur hi hj, list_getD_eq_getElem cur 0 hi]; simp [hki]]
              exact List.getElem_mem _
            · by_cases hkj : k = j
              · rw [show cur[k] = (listSwap cur i j)[i]'(by rw [listSwap_len]; exact hi) by
                  rw [← list_getD_eq_getElem (listSwap cur i j) 0 (by rw [listSwap_len]; exact hi), listSwap_getD cur hi hj, list_getD_eq_getElem cur 0 hj]
                  simp [show ¬ i = j by omega, hkj]]
                exact List.getElem_mem _
              · rw [show cur[k] = (listSwap cur i j)[k]'(by rw [listSwap_len]; exact hk) by
                  rw [← list_getD_eq_getElem (listSwap cur i j) 0 (by rw [listSwap_len]; exact hk), listSwap_getD cur hi hj, list_getD_eq_getElem cur 0 hk]
                  simp [hki, hkj]]
                exact List.getElem_mem _
        have hstep := fun (cur' : List Nat) (acc' : List (Nat × Nat)) (hlen' : cur'.length = cur.length)
            (hperm' : cur'.Perm cur) (hacc' : ∀ q ∈ acc', q.1 < q.2 ∧ q.2 < cur'.length)
            (hpre : ∀ t < i, cur'.getD t 0 = cur.getD t 0)
            (hmin_i : ∀ t, i ≤ t → t < cur'.length → cur'.getD i 0 ≤ cur'.getD t 0) => by
          have hord' : ∀ a b, a < cur'.length - rem → a < b → b < cur'.length → cur'.getD a 0 < cur'.getD b 0 := by
            intro a b ha hab hb
            by_cases hai : a < i
            · rw [hpre a hai]
              by_cases hbi : b < i
              · rw [hpre b hbi]; exact hord a b (by omega) hab (by omega)
              · -- cur'[b] is among cur[i..]
                have hmem : cur'.getD b 0 ∈ cur := hperm'.subset (by rw [list_getD_eq_getElem _ _ hb]; exact List.getElem_mem hb)
                obtain ⟨c, hc, hce⟩ := List.getElem_of_mem hmem
                have hcb : cur'.getD b 0 = cur.getD c 0 := by rw [list_getD_eq_getElem _ _ hc, hce]
                have hci : i ≤ c := by
                  by_contra hlt; push Not at hlt
                  have hca : cur'.getD c 0 = cur.getD c 0 := hpre c hlt
                  rw [list_getD_eq_getElem cur' 0 (by omega : c < cur'.length), list_getD_eq_getElem cur 0 hc] at hca
                  rw [list_getD_eq_getElem cur' 0 hb, list_getD_eq_getElem cur 0 hc] at hcb
                  have hnd' := (hperm'.trans hperm).nodup_iff.mpr hnd
                  have := (List.Nodup.getElem_inj_iff hnd').mp (hcb.trans hca.symm); omega
                rw [hcb]; exact hord a c (by omega) (by omega) hc
            · have hae : a = i := by omega
              rw [hae]
              have hle := hmin_i b (by omega) hb
              have hne : cur'.getD i 0 ≠ cur'.getD b 0 := by
                rw [list_getD_eq_getElem _ _ (by omega : i < cur'.length), list_getD_eq_getElem _ _ hb]
                intro hc; have hnd' := (hperm'.trans hperm).nodup_iff.mpr hnd
                exact absurd ((List.Nodup.getElem_inj_iff hnd').mp hc) (by omega)
              omega
          exact ih cur' acc' (by omega) (hperm'.trans hperm) hacc' hord'
        split_ifs with hij
        · have hst := hstep (listSwap cur i j) ((i, j) :: acc) (listSwap_len cur i j) hperm_swap
            (fun q hq => by rw [listSwap_len]; rcases List.mem_cons.mp hq with rfl | h; exact ⟨hij, hj⟩; exact hacc q h)
            (fun t ht => by rw [listSwap_getD cur hi hj]; simp [show ¬ t = i by omega, show ¬ t = j by omega])
            (fun t ht htl => by
              rw [listSwap_len] at htl; rw [listSwap_getD cur hi hj, listSwap_getD cur hi hj]
              simp only [show ¬ i = j by omega, ↓reduceIte]
              by_cases htj : t = j
              · rw [htj]; simp only [↓reduceIte]; exact hj_min.1
              · by_cases hti : t = i
                · rw [hti]; simp only [show ¬ i = j by omega, ↓reduceIte, le_refl]
                · simp only [htj, hti, ↓reduceIte]
                  simpa [j, List.getD_eq_getElem?_getD, List.getElem?_drop, show i + (t - i) = t by omega] using
                    hj_min.2 (t - i) (by simp; omega))
          have hrev_drop : ∀ (L : List (Nat × Nat)), L.take (acc.length + 1) = acc.reverse ++ [(i, j)] →
              L.drop acc.length = (i, j) :: L.drop (acc.length + 1) := by
            intro L ht
            have hle : acc.length < L.length := by
              have := congrArg List.length ht; simp at this; omega
            rw [List.drop_eq_getElem_cons hle]
            congr 1
            have := congrArg (fun z => z[acc.length]?) ht
            rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_eq_getElem hle,
              List.getElem?_append_right (by simp)] at this
            simpa using this
          have ht0 : (selSortAux rem (listSwap cur i j) ((i, j) :: acc)).2.take acc.length = acc.reverse := by
            have h1 := congrArg (List.take acc.length) hst.2.1
            simp only [List.length_cons, List.reverse_cons, List.take_take, Nat.min_eq_left (Nat.le_succ _)] at h1
            rw [List.take_append_of_le_length (by simp)] at h1
            rw [List.take_of_length_le (l := acc.reverse) (by simp)] at h1
            exact h1
          refine ⟨?_, ht0, fun q hq => by rw [listSwap_len] at hst; exact hst.2.2.1 q hq,
            fun a b hab hb => by rw [listSwap_len] at hst; exact hst.2.2.2.1 a b hab hb,
            by rw [listSwap_len] at hst; exact hst.2.2.2.2⟩
          rw [hst.1, hrev_drop _ (by simpa using hst.2.1)]; rfl
        · have hst := hstep cur acc rfl (List.Perm.refl cur) hacc (fun _ _ => rfl) (fun t ht htl => by
            have hji : j = i := by rcases hj_bd with h | h <;> omega
            rw [← hji]; simpa [j, List.getD_eq_getElem?_getD, List.getElem?_drop, show i + (t - i) = t by omega] using
              hj_min.2 (t - i) (by simp; omega))
          exact hst
  have h := haux xs.length xs [] le_rfl (List.Perm.refl xs) (fun _ h => by simp at h) (fun _ _ ha => by omega)
  simp only [selSortSwaps, List.length_nil, List.drop_zero, List.take_zero] at h ⊢
  refine ⟨h.1, h.2.2.1, List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_⟩
  have := h.2.2.2.1 a b hab (by omega)
  rwa [list_getD_eq_getElem _ _ ha, list_getD_eq_getElem _ _ hb] at this

end C100a
