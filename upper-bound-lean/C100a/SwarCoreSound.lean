module

public import C100a.SwarCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic
import C100a.Defs

/-!
# Soundness Proofs for Arbitrary `2^k`-Lane SWAR-in-GMP Primitives (`C100a.SwarCore`)

Covers `dupPow2`, `repLane2`, `mul_repLane2_one`, `swarCheckVecFast`, `allLanesLt62N`,
`lowMaskPow2`, `bitHighPow2`, `patHighW`, `sosStepW`, and `sos12W` (4096-lane in-word Yates SOS).
-/

@[expose] public section

namespace C100a

theorem testBit_laneGet_eq (w i k : Nat) (hk : k < 64) :
    Nat.testBit (laneGet w i) k = Nat.testBit w (64 * i + k) := by
  simp only [laneGet, laneMod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hk,
    decide_true, Bool.true_and]

theorem or_shiftLeft_eq_add {a b s : Nat} (ha : a < 2 ^ s) :
    a ||| (b <<< s) = a + b * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < s
  · simp only [show ¬ s ≤ k by omega, decide_false, Bool.false_and, Bool.or_false,
      Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ s = 2 ^ k * (2 * 2 ^ (s - k - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [hp, ← Nat.mul_assoc, Nat.mul_comm b, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      show b * (2 * 2 ^ (s - k - 1)) = 2 * (b * 2 ^ (s - k - 1)) by ring, Nat.add_mul_mod_self_left]
  · have h0 : Nat.testBit a k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [h0, show s ≤ k by omega, decide_true, Bool.true_and, Bool.false_or,
      Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt ha, Nat.zero_add]

theorem testBit_add_shiftLeft {a b s k : Nat} (ha : a < 2 ^ s) :
    Nat.testBit (a ||| (b <<< s)) k = if k < s then Nat.testBit a k else Nat.testBit b (k - s) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < s
  · simp [hk, show ¬ s ≤ k by omega]
  · have h0 : Nat.testBit a k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hk, show s ≤ k by omega, h0]

theorem dupPow2_bit_spec : ∀ (k stride x : Nat), 0 < stride → x < 2 ^ stride →
    dupPow2 stride k x < 2 ^ (stride * 2 ^ k) ∧
    ∀ pos, Nat.testBit (dupPow2 stride k x) pos =
      (decide (pos < stride * 2 ^ k) && Nat.testBit x (pos % stride))
  | 0, stride, x, hs, hx => by
      refine ⟨by simpa [dupPow2] using hx, fun pos => ?_⟩
      simp only [dupPow2, Nat.pow_zero, Nat.mul_one]
      by_cases hp : pos < stride
      · simp [hp, Nat.mod_eq_of_lt hp]
      · have h0 : Nat.testBit x pos = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hp, h0]
  | k + 1, stride, x, hs, hx => by
      unfold dupPow2
      have hy_lt : x ||| (x <<< stride) < 2 ^ (2 * stride) := by
        rw [or_shiftLeft_eq_add hx, show 2 * stride = stride + stride by omega, Nat.pow_add]
        have h1 : (x + 1) * 2 ^ stride ≤ 2 ^ stride * 2 ^ stride := Nat.mul_le_mul_right _ hx
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have ih := dupPow2_bit_spec k (2 * stride) (x ||| (x <<< stride)) (by omega) hy_lt
      have hmul : 2 * stride * 2 ^ k = stride * 2 ^ (k + 1) := by rw [Nat.pow_succ]; ring
      rw [hmul] at ih
      refine ⟨ih.1, fun pos => ?_⟩
      rw [ih.2 pos]
      congr 1
      rw [testBit_add_shiftLeft hx]
      have hmod2 : pos % (2 * stride) < 2 * stride := Nat.mod_lt pos (by omega)
      have hmod_eq : pos % (2 * stride) % stride = pos % stride :=
        Nat.mod_mod_of_dvd pos ⟨2, by ring⟩
      by_cases h1 : pos % (2 * stride) < stride
      · simp only [h1, ↓reduceIte, ← hmod_eq, Nat.mod_eq_of_lt h1]
      · simp only [h1, ↓reduceIte]
        have hsub : pos % stride = pos % (2 * stride) - stride := by
          rw [← hmod_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub]

theorem dupPow2_spec (k s x : Nat) (hs : 0 < s) (hx : x < 2 ^ (64 * s)) :
    dupPow2 (64 * s) k x < 2 ^ (64 * (s * 2 ^ k)) ∧
    ∀ i < s * 2 ^ k, laneGet (dupPow2 (64 * s) k x) i = laneGet x (i % s) := by
  have hb := dupPow2_bit_spec k (64 * s) x (by omega) hx
  have hmul : 64 * s * 2 ^ k = 64 * (s * 2 ^ k) := by ring
  rw [hmul] at hb
  refine ⟨hb.1, fun i hi => ?_⟩
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hbl : b < 64
  · rw [testBit_laneGet_eq _ i b hbl, testBit_laneGet_eq _ (i % s) b hbl, hb.2]
    have hlt : 64 * i + b < 64 * (s * 2 ^ k) := by
      have : 64 * (i + 1) ≤ 64 * (s * 2 ^ k) := Nat.mul_le_mul_left 64 hi
      omega
    simp only [hlt, decide_true, Bool.true_and]
    congr 1
    have hdm := Nat.div_add_mod i s
    have hmod_lt : 64 * (i % s) + b < 64 * s := by
      have : i % s + 1 ≤ s := Nat.mod_lt i hs
      have : 64 * (i % s + 1) ≤ 64 * s := Nat.mul_le_mul_left 64 this
      omega
    have heq : 64 * i + b = (64 * s) * (i / s) + (64 * (i % s) + b) := by
      calc 64 * i + b = 64 * (s * (i / s) + i % s) + b := by rw [hdm]
        _ = (64 * s) * (i / s) + (64 * (i % s) + b) := by ring
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
  · have hge : 64 ≤ b := by omega
    have h0 := fun z => Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt z (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega : 0 < 2) hge))
    simp only [laneGet, laneMod, h0]

theorem repLane2_spec {v : Nat} (k : Nat) (hv : v < 2 ^ 64) :
    repLane2 v k < 2 ^ (64 * 2 ^ k) ∧ ∀ i < 2 ^ k, laneGet (repLane2 v k) i = v := by
  have h := dupPow2_spec k 1 v (by omega) (by simpa only [Nat.mul_one] using hv)
  simp only [Nat.mul_one, Nat.one_mul] at h
  exact ⟨h.1, fun i hi => by unfold repLane2; rw [h.2 i hi, Nat.mod_one]; simp only [laneGet, laneMod, Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt hv]⟩

theorem mul_repLane2_one (k : Nat) {u : Nat} (hu : u < 2 ^ 64) :
    u * repLane2 1 k = repLane2 u k := by
  have hgen : ∀ (m stride a : Nat), a < 2 ^ stride → u * a < 2 ^ stride →
      u * dupPow2 stride m a = dupPow2 stride m (u * a) := by
    intro m; induction m with
    | zero => intro _ _ _ _; rfl
    | succ m ih =>
        intro stride a ha hua
        unfold dupPow2
        have hx1 : a ||| (a <<< stride) = a + a * 2 ^ stride := or_shiftLeft_eq_add ha
        have hx2 : u * a ||| ((u * a) <<< stride) = u * a + u * a * 2 ^ stride := or_shiftLeft_eq_add hua
        have hmul_eq : u * (a ||| (a <<< stride)) = u * a ||| ((u * a) <<< stride) := by
          rw [hx1, hx2, Nat.mul_add, Nat.mul_assoc]
        have ha2 : a ||| (a <<< stride) < 2 ^ (2 * stride) := by
          rw [hx1, show 2 * stride = stride + stride by omega, Nat.pow_add]
          have := Nat.mul_le_mul_right (2 ^ stride) ha; rw [Nat.succ_mul] at this; omega
        have hua2 : u * (a ||| (a <<< stride)) < 2 ^ (2 * stride) := by
          rw [hmul_eq, hx2, show 2 * stride = stride + stride by omega, Nat.pow_add]
          have := Nat.mul_le_mul_right (2 ^ stride) hua; rw [Nat.succ_mul] at this; omega
        rw [ih (2 * stride) _ ha2 hua2, hmul_eq]
  simpa [repLane2] using hgen k 64 1 (by decide) (by simpa using hu)

theorem swarCheckVecFast_sound (k : Nat) {w forbHigh limVec : Nat} {limFn : Nat → Nat}
    (hw_lt : w < 2 ^ (64 * 2 ^ k)) (hw_lanes : ∀ i < 2 ^ k, laneGet w i < laneHalf)
    (hlv_lt : limVec < 2 ^ (64 * 2 ^ k))
    (hlv_lanes : ∀ i < 2 ^ k, laneGet limVec i = laneHalf + limFn i ∧ limFn i < laneHalf)
    (hok : swarCheckVecFast (repLane2 laneHalf k) w forbHigh limVec = true) :
    ∀ i < 2 ^ k, Nat.testBit forbHigh (64 * i + 63) = true ∨ laneGet w i ≤ limFn i := by
  unfold swarCheckVecFast at hok; simp only [beq_iff_eq] at hok
  have hsub_lane : ∀ i < 2 ^ k, laneGet (limVec - w) i = laneHalf + limFn i - laneGet w i := fun i hi => by
    have hle : ∀ j < 2 ^ k, laneGet w j ≤ laneGet limVec j := fun j hj => by
      rw [(hlv_lanes j hj).1]; have := hw_lanes j hj; omega
    rw [laneGet_sub_no_borrow (2 ^ k) limVec w hlv_lt hw_lt hle i hi, (hlv_lanes i hi).1]
  have hh_lt : laneHalf < 2 ^ 64 := by decide
  intro i hi
  have htb := congrArg (fun x => Nat.testBit x (64 * i + 63)) hok
  rw [Nat.testBit_and, Nat.testBit_or] at htb
  have hhb : Nat.testBit (repLane2 laneHalf k) (64 * i + 63) = true := by
    rw [← testBit_laneGet_eq _ i 63 (by omega), (repLane2_spec k hh_lt).2 i hi]; decide
  rw [hhb, Bool.and_true, Bool.or_eq_true] at htb
  cases htb with
  | inl hsub_bit =>
      right
      have hbit_lane : Nat.testBit (laneGet (limVec - w) i) 63 = true := by
        rw [testBit_laneGet_eq _ i 63 (by omega)]; exact hsub_bit
      rw [hsub_lane i hi] at hbit_lane
      by_cases hle : laneGet w i ≤ limFn i
      · exact hle
      · exfalso
        have hlt63 : laneHalf + limFn i - laneGet w i < 2 ^ 63 := by
          have := hw_lanes i hi; unfold laneHalf at this ⊢; omega
        rw [Nat.testBit_lt_two_pow hlt63] at hbit_lane; exact Bool.false_ne_true hbit_lane
  | inr hforb => exact Or.inl hforb

theorem allLanesLt62N_sound (k : Nat) {w : Nat}
    (h : allLanesLt62N (64 * 2 ^ k) (repLane2 (3 * laneBias) k) w = true) :
    w < 2 ^ (64 * 2 ^ k) ∧ ∀ i < 2 ^ k, laneGet w i < 2 ^ 62 := by
  unfold allLanesLt62N at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have hcb : 3 * laneBias < 2 ^ 64 := by decide
  have htl := (repLane2_spec k hcb).2 i hi
  have htb : ∀ b, (b = 62 ∨ b = 63) → Nat.testBit (laneGet w i) b = false := by
    intro b hb
    have hbl : b < 64 := by omega
    have h0 := congrArg (fun x => Nat.testBit x (64 * i + b)) h.2
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    have hm1 : Nat.testBit (repLane2 (3 * laneBias) k) (64 * i + b) = true := by
      rw [← testBit_laneGet_eq _ i b hbl, htl]; rcases hb with rfl | rfl <;> decide
    rw [hm1, Bool.and_true] at h0; rw [testBit_laneGet_eq _ i b hbl]; exact h0
  have hlt64 : laneGet w i < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
  have h62 := htb 62 (Or.inl rfl); have h63 := htb 63 (Or.inr rfl)
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h62 h63
  have : 2 ^ 64 = 2 ^ 62 * 4 := by decide
  have : 2 ^ 63 = 2 ^ 62 * 2 := by decide
  omega

private theorem testBit_pow2_sub_one (n k : Nat) : Nat.testBit (2 ^ n - 1) k = decide (k < n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hk : k < n + 1
      · simp only [hk, decide_true, decide_eq_true_eq]
        have hp : 2 ^ (n + 1) - 1 = 2 ^ k * (2 ^ (n + 1 - k) - 1) + (2 ^ k - 1) := by
          have : 2 ^ k * 2 ^ (n + 1 - k) = 2 ^ (n + 1) := by rw [← Nat.pow_add]; congr 1; omega
          have hle : 2 ^ k ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : k ≤ n + 1)
          rw [Nat.mul_sub, Nat.mul_one, this]; have := Nat.two_pow_pos k; have := Nat.two_pow_pos (n + 1); omega
        rw [hp, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt (by have := Nat.two_pow_pos k; omega), Nat.add_zero]
        have hev : 2 ^ (n + 1 - k) = 2 * 2 ^ (n - k) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [hev]; have := Nat.two_pow_pos (n - k); omega
      · simp only [hk, decide_false, decide_eq_false_iff_not]
        have hlt : 2 ^ (n + 1) - 1 < 2 ^ k := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n + 1 ≤ k)
          have := Nat.two_pow_pos (n + 1); omega
        rw [Nat.div_eq_of_lt hlt]; omega

theorem testBit_lowMaskPow2 {k b : Nat} (hb : b < k) (pos : Nat) :
    Nat.testBit (lowMaskPow2 k b) pos = (decide (pos < 64 * 2 ^ k) && !Nat.testBit (pos / 64) b) := by
  unfold lowMaskPow2
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have hst : 128 * 2 ^ b = 2 * (64 * 2 ^ b) := by ring
  have h1 : 2 ^ (64 * 2 ^ b) - 1 < 2 ^ (128 * 2 ^ b) := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 64 * 2 ^ b ≤ 128 * 2 ^ b by omega)
    have := Nat.two_pow_pos (64 * 2 ^ b); omega
  have hd := dupPow2_bit_spec (k - 1 - b) (128 * 2 ^ b) (2 ^ (64 * 2 ^ b) - 1) (by positivity) h1
  have hlen : 128 * 2 ^ b * 2 ^ (k - 1 - b) = 64 * 2 ^ k := by
    have : 2 ^ b * 2 ^ (k - 1 - b) = 2 ^ (k - 1) := by rw [← Nat.pow_add]; congr 1; omega
    have : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← Nat.pow_succ']; congr 1; omega
    linarith
  rw [hd.2 pos, hlen, testBit_pow2_sub_one]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
  have hdm := Nat.div_add_mod pos (128 * 2 ^ b)
  set r := pos % (128 * 2 ^ b)
  have hr : r < 128 * 2 ^ b := Nat.mod_lt pos (by omega)
  have hq : pos / 64 = 2 * (2 ^ b * (pos / (128 * 2 ^ b))) + r / 64 := by
    conv_lhs => rw [show pos = 64 * (2 * (2 ^ b * (pos / (128 * 2 ^ b)))) + r by linarith]
    exact Nat.mul_add_div (by omega) _ r
  have hq2 : (pos / 64) / 2 ^ b = 2 * (pos / (128 * 2 ^ b)) + (r / 64) / 2 ^ b := by
    rw [hq, show 2 * (2 ^ b * (pos / (128 * 2 ^ b))) = 2 ^ b * (2 * (pos / (128 * 2 ^ b))) by ring,
      Nat.mul_add_div h2b]
  rw [hq2, Nat.mul_add_mod, Nat.div_div_eq_div_mul]
  have hlt2 : r / (64 * 2 ^ b) < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  constructor
  · intro h; rw [Nat.div_eq_of_lt h]; omega
  · intro h; by_contra hge; have : r / (64 * 2 ^ b) = 1 := by
      have : 1 ≤ r / (64 * 2 ^ b) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega
    rw [this] at h; omega

theorem testBit_bitHighPow2 {k b i : Nat} (hb : b < k) (hi : i < 2 ^ k) :
    Nat.testBit (bitHighPow2 k b (repLane2 laneHalf k)) (64 * i + 63) = Nat.testBit i b := by
  unfold bitHighPow2
  have hh : Nat.testBit (repLane2 laneHalf k) (64 * i + 63) = true := by
    rw [← testBit_laneGet_eq _ i 63 (by omega), (repLane2_spec k (by decide)).2 i hi]; decide
  rw [Nat.testBit_and, hh, Bool.and_true, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
  have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
  by_cases hge : 64 * 2 ^ b ≤ 64 * i + 63
  · have hib : 2 ^ b ≤ i := by omega
    simp only [hge, decide_true, Bool.true_and, testBit_lowMaskPow2 hb]
    have hlt : 64 * i + 63 - 64 * 2 ^ b < 64 * 2 ^ k := by omega
    have hdiv : (64 * i + 63 - 64 * 2 ^ b) / 64 = i - 2 ^ b := by omega
    simp only [hlt, decide_true, Bool.true_and, hdiv, Nat.testBit_eq_decide_div_mod_eq]
    have hs : (i - 2 ^ b) / 2 ^ b + 1 = i / 2 ^ b := by
      rw [show i - 2 ^ b = i - 2 ^ b * 1 by omega, Nat.sub_mul_div]; have := (Nat.le_div_iff_mul_le h2b).mpr (by omega : 1 * 2 ^ b ≤ i); omega
    cases h : decide ((i / 2 ^ b) % 2 = 1) <;> simp_all <;> omega
  · simp only [hge, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (by omega : i < 2 ^ b)).symm

theorem patHighW_sound (bms : List Nat) {pat i : Nat}
    (hbm : ∀ j < bms.length, Nat.testBit (bms.getD j 0) (64 * i + 63) = Nat.testBit i j)
    (hpat : pat < 2 ^ bms.length) (hi : i < 2 ^ bms.length) :
    Nat.testBit (patHighW bms (repLane2 laneHalf bms.length) pat) (64 * i + 63) = ((pat &&& i) == pat) := by
  have hh : Nat.testBit (repLane2 laneHalf bms.length) (64 * i + 63) = true := by
    rw [← testBit_laneGet_eq _ i 63 (by omega), (repLane2_spec bms.length (by decide)).2 i hi]; decide
  have haux : ∀ (bs : List Nat) (b0 p acc : Nat),
      (∀ j < bs.length, Nat.testBit (bs.getD j 0) (64 * i + 63) = Nat.testBit i (b0 + j)) →
      Nat.testBit (patHighAux bs p acc) (64 * i + 63) =
        (Nat.testBit acc (64 * i + 63) &&
          decide (∀ j < bs.length, Nat.testBit p j = true → Nat.testBit i (b0 + j) = true)) := by
    intro bs; induction bs with
    | nil => intro b0 p acc _; simp [patHighAux]
    | cons x r ih =>
        intro b0 p acc hx
        simp only [patHighAux]
        rw [ih (b0 + 1) (p >>> 1) _ (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hx (j + 1) (by simp; omega))]
        have hx0 := hx 0 (by simp); simp at hx0
        by_cases hp0 : (p &&& 1) == 1
        · simp only [hp0, ↓reduceIte, Nat.testBit_and, hx0, Bool.and_assoc]
          congr 1; apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons]
          constructor
          · rintro ⟨hi0, hr⟩ j hj hpj
            cases j with
            | zero => exact hi0
            | succ j' => rw [show b0 + (j' + 1) = (b0 + 1) + j' by omega]; exact hr j' (by omega) (by simpa [Nat.testBit_shiftRight, Nat.add_comm] using hpj)
          · intro hall
            refine ⟨hall 0 (by omega) (by rw [Nat.testBit_zero]; have := beq_iff_eq.mp hp0; rw [Nat.and_one_is_mod] at this; simp [this]),
              fun j' hj' hpj' => by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hall (j' + 1) (by omega) (by simpa [Nat.testBit_shiftRight, Nat.add_comm] using hpj')⟩
        · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
          congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, List.length_cons]
          have hpz : Nat.testBit p 0 = false := by
            rw [Nat.testBit_zero]; have : p &&& 1 ≠ 1 := fun hc => hp0 (beq_iff_eq.mpr hc)
            rw [Nat.and_one_is_mod] at this; simp [show p % 2 = 0 by omega]
          constructor
          · intro hr j hj hpj
            cases j with
            | zero => simp [hpz] at hpj
            | succ j' => simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hr j' (by omega) (by simpa [Nat.testBit_shiftRight, Nat.add_comm] using hpj)
          · intro hall j' hj' hpj'
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hall (j' + 1) (by omega) (by simpa [Nat.testBit_shiftRight, Nat.add_comm] using hpj')
  unfold patHighW; rw [haux bms 0 pat _ (fun j hj => by simpa using hbm j hj), hh, Bool.true_and]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq, Nat.zero_add]
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases hpk : Nat.testBit pat k
    · simp
    · have hk : k < bms.length := by
        by_contra hge
        have hge' : bms.length ≤ k := Nat.le_of_not_lt hge
        have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by omega : 0 < 2) hge'))
        rw [h0] at hpk; exact Bool.false_ne_true hpk
      simp [h k hk hpk]
  · intro heq j _ hpj
    have := congrArg (fun x => Nat.testBit x j) heq
    rw [Nat.testBit_and, hpj, Bool.true_and] at this; exact this

private theorem lt_two_pow_of_testBit {x n : Nat} (h : ∀ k ≥ n, Nat.testBit x k = false) : x < 2 ^ n := by
  by_contra hge; push Not at hge
  have hm : x / 2 ^ n ≠ 0 := by have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega : 1 * 2 ^ n ≤ x); omega
  obtain ⟨r, hr⟩ : ∃ r, Nat.testBit (x / 2 ^ n) r = true := by
    by_contra hall; push Not at hall
    apply hm; apply Nat.eq_of_testBit_eq; intro r; rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall r)
  have h1 := h (n + r) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.testBit_eq_decide_div_mod_eq] at h1
  simp [hr] at h1

theorem sosStepW_spec (b : Nat) (hb : b < 12) {x : Nat} (hx : x < 2 ^ (64 * 2 ^ 12))
    (hnc : ∀ i < 2 ^ 12, laneGet x i + (if Nat.testBit i b then laneGet x (i - 2 ^ b) else 0) < 2 ^ 64) :
    let y := sosStepW (lowMaskPow2 12 b) (64 <<< b) x
    y < 2 ^ (64 * 2 ^ 12) ∧
    ∀ i < 2 ^ 12, laneGet y i = laneGet x i + (if Nat.testBit i b then laneGet x (i - 2 ^ b) else 0) := by
  intro y
  set z := (x &&& lowMaskPow2 12 b) <<< (64 <<< b)
  have hz_lt : z < 2 ^ (64 * 2 ^ 12) := by
    apply lt_two_pow_of_testBit; intro pos hpos
    dsimp only [z]; rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
    by_cases hge : 64 * 2 ^ b ≤ pos
    · simp only [hge, decide_true, Bool.true_and, Nat.testBit_and, testBit_lowMaskPow2 hb]
      by_cases hlt : pos - 64 * 2 ^ b < 64 * 2 ^ 12
      · simp only [hlt, decide_true, Bool.true_and, Bool.and_eq_false_iff, Bool.not_eq_false']
        right
        set q := (pos - 64 * 2 ^ b) / 64
        have hq_lo : 2 ^ 12 - 2 ^ b ≤ q := by omega
        have hq_hi : q < 2 ^ 12 := by omega
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
        have h12 : 2 ^ 12 = 2 ^ b * (2 * 2 ^ (11 - b)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        have hqd : q / 2 ^ b = 2 * 2 ^ (11 - b) - 1 := by
          have : (2 * 2 ^ (11 - b) - 1) * 2 ^ b = 2 ^ 12 - 2 ^ b := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← h12]
          have h1 : 2 * 2 ^ (11 - b) - 1 ≤ q / 2 ^ b := (Nat.le_div_iff_mul_le h2b).mpr (by omega)
          have h2 : q / 2 ^ b < 2 * 2 ^ (11 - b) := (Nat.div_lt_iff_lt_mul h2b).mpr (by rw [Nat.mul_comm, ← h12]; exact hq_hi)
          omega
        rw [hqd]; have := Nat.two_pow_pos (11 - b); omega
      · simp only [hlt, decide_false, Bool.false_and, Bool.and_false]
    · simp only [hge, decide_false, Bool.false_and]
  have hz_lane : ∀ i < 2 ^ 12, laneGet z i = if Nat.testBit i b then laneGet x (i - 2 ^ b) else 0 := by
    intro i hi; apply Nat.eq_of_testBit_eq; intro k
    by_cases hkl : k < 64
    · rw [testBit_laneGet_eq _ i k hkl]
      dsimp only [z]; rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
      by_cases htb : Nat.testBit i b = true
      · simp only [htb, ↓reduceIte, testBit_laneGet_eq _ (i - 2 ^ b) k hkl]
        have hib : 2 ^ b ≤ i := by
          by_contra hlt; have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt); simp [this] at htb
        have hge : 64 * 2 ^ b ≤ 64 * i + k := by omega
        have hlt : 64 * i + k - 64 * 2 ^ b < 64 * 2 ^ 12 := by omega
        have hsub : 64 * i + k - 64 * 2 ^ b = 64 * (i - 2 ^ b) + k := by omega
        have hdiv : (64 * (i - 2 ^ b) + k) / 64 = i - 2 ^ b := by omega
        have hnb : Nat.testBit (i - 2 ^ b) b = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
          have h2b := Nat.two_pow_pos b
          have hs : (i - 2 ^ b) / 2 ^ b + 1 = i / 2 ^ b := by
            rw [show i - 2 ^ b = i - 2 ^ b * 1 by omega, Nat.sub_mul_div]
            have := (Nat.le_div_iff_mul_le h2b).mpr (by omega : 1 * 2 ^ b ≤ i); omega
          omega
        rw [hsub]; simp only [hge, decide_true, Bool.true_and, Nat.testBit_and, testBit_lowMaskPow2 hb,
          show 64 * (i - 2 ^ b) + k < 64 * 2 ^ 12 by omega, hdiv, hnb, Bool.not_false, Bool.and_true]
      · simp only [htb, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
        by_cases hge : 64 * 2 ^ b ≤ 64 * i + k
        · have hib : 2 ^ b ≤ i := by omega
          simp only [hge, decide_true, Bool.true_and, Nat.testBit_and, testBit_lowMaskPow2 hb]
          have hdiv : (64 * i + k - 64 * 2 ^ b) / 64 = i - 2 ^ b := by omega
          have hnb : Nat.testBit (i - 2 ^ b) b = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
            have h2b := Nat.two_pow_pos b
            have hs : (i - 2 ^ b) / 2 ^ b + 1 = i / 2 ^ b := by
              rw [show i - 2 ^ b = i - 2 ^ b * 1 by omega, Nat.sub_mul_div]
              have := (Nat.le_div_iff_mul_le h2b).mpr (by omega : 1 * 2 ^ b ≤ i); omega
            omega
          simp [hdiv, hnb]
        · simp [hge]
    · have hge : 64 ≤ k := by omega
      have h0 := fun z => Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt z (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega : 0 < 2) hge))
      split_ifs <;> simp only [laneGet, laneMod, h0, Nat.zero_testBit]
  have hadd := laneGet_add_no_carry (2 ^ 12) x z hx hz_lt (fun j hj => by rw [hz_lane j hj]; exact hnc j hj)
  exact ⟨hadd.1, fun i hi => by dsimp only [y, sosStepW]; rw [hadd.2 i hi, hz_lane i hi]⟩

def sosLoopW : Nat → Nat → Nat
  | 0, x => x
  | b + 1, x => sosStepW (lowMaskPow2 12 b) (64 <<< b) (sosLoopW b x)

theorem sos12W_eq_loop (x : Nat) : sos12W x = sosLoopW 12 x := by
  rfl

theorem sos12W_spec {x : Nat} (hx : x < 2 ^ (64 * 2 ^ 12))
    (hsum : ∀ i < 2 ^ 12, (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet x t else 0) < 2 ^ 60) :
    sos12W x < 2 ^ (64 * 2 ^ 12) ∧
    ∀ i < 2 ^ 12, laneGet (sos12W x) i = ∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t then laneGet x t else 0 := by
  have hinv : ∀ b ≤ 12,
      sosLoopW b x < 2 ^ (64 * 2 ^ 12) ∧
      ∀ i < 2 ^ 12, laneGet (sosLoopW b x) i =
        ∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t && (t >>> b) == (i >>> b) then laneGet x t else 0 := by
    intro b; induction b with
    | zero =>
        intro _; refine ⟨hx, fun i hi => ?_⟩
        rw [Finset.sum_eq_single i]
        · simp only [sosLoopW, Nat.and_self, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        · intro t _ hti
          have hf : ((t &&& i) == t && (t >>> 0) == (i >>> 0)) = false := by
            simp only [Nat.shiftRight_zero, beq_false_of_ne hti, Bool.and_false]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
        · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    | succ b ih =>
        intro hb
        obtain ⟨hprev_lt, hprev_l⟩ := ih (by omega)
        have hstep := sosStepW_spec b (by omega) hprev_lt
        have hsub_le : ∀ i < 2 ^ 12,
            (∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t && (t >>> (b + 1)) == (i >>> (b + 1)) then laneGet x t else 0) < 2 ^ 60 := fun i hi =>
          lt_of_le_of_lt (Finset.sum_le_sum fun t _ => by
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (Bool.and_eq_true_iff.mp h1).1 h2
            · exact Nat.zero_le _
            · exact le_rfl) (hsum i hi)
        have hsplit : ∀ i < 2 ^ 12,
            laneGet (sosLoopW b x) i + (if Nat.testBit i b then laneGet (sosLoopW b x) (i - 2 ^ b) else 0) =
            ∑ t ∈ Finset.range (2 ^ 12), if (t &&& i) == t && (t >>> (b + 1)) == (i >>> (b + 1)) then laneGet x t else 0 := by
          intro i hi
          rw [hprev_l i hi]
          by_cases htb : Nat.testBit i b = true
          · have hib : 2 ^ b ≤ i := by by_contra hlt; have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt); simp [this] at htb
            have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
            simp only [htb, ↓reduceIte, hprev_l (i - 2 ^ b) (by omega), ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hbit_eq : ∀ u v k, u >>> k = v >>> k ↔ ∀ j ≥ k, Nat.testBit u j = Nat.testBit v j := fun u v k => by
              constructor
              · intro heq j hj; have := congrArg (fun z => Nat.testBit z (j - k)) heq
                simpa [Nat.testBit_shiftRight, show k + (j - k) = j by omega] using this
              · intro hall; apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_shiftRight]; exact hall (k + j) (by omega)
            have hi_sub : ∀ j, Nat.testBit (i - 2 ^ b) j = if j = b then false else Nat.testBit i j := fun j => by
              rw [Nat.testBit_eq_decide_div_mod_eq]
              have h2b := Nat.two_pow_pos b
              by_cases hjb : j = b
              · subst hjb; simp only [↓reduceIte, decide_eq_false_iff_not]
                rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
                have hs : (i - 2 ^ j) / 2 ^ j + 1 = i / 2 ^ j := by
                  rw [show i - 2 ^ j = i - 2 ^ j * 1 by omega, Nat.sub_mul_div]
                  have := (Nat.le_div_iff_mul_le h2b).mpr (by omega : 1 * 2 ^ j ≤ i); omega
                omega
              · simp only [hjb, ↓reduceIte, ← Nat.testBit_eq_decide_div_mod_eq]
                by_cases hjlt : j < b
                · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
                  have hd : 2 ^ b = 2 ^ j * (2 * 2 ^ (b - j - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                  rw [hd, Nat.sub_mul_div]
                  have hge : 2 * 2 ^ (b - j - 1) ≤ i / 2 ^ j := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by rw [Nat.mul_comm, ← hd]; exact hib)
                  have heven : (i / 2 ^ j - 2 * 2 ^ (b - j - 1)) % 2 = (i / 2 ^ j) % 2 := by
                    set q := i / 2 ^ j; set m := 2 ^ (b - j - 1); omega
                  rw [heven]
                · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
                  have hi_eq : (i - 2 ^ b) / 2 ^ j = i / 2 ^ j := by
                    have h2j : 2 ^ j = 2 ^ b * 2 ^ (j - b) := by rw [← Nat.pow_add]; congr 1; omega
                    rw [h2j, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
                    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
                    have hs : (i - 2 ^ b) / 2 ^ b + 1 = i / 2 ^ b := by
                      rw [show i - 2 ^ b = i - 2 ^ b * 1 by omega, Nat.sub_mul_div]
                      have := (Nat.le_div_iff_mul_le h2b).mpr (by omega : 1 * 2 ^ b ≤ i); omega
                    have h2jb : 2 ^ (j - b) = 2 * 2 ^ (j - b - 1) := by rw [← Nat.pow_succ']; congr 1; omega
                    rw [h2jb, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
                    congr 1; omega
                  rw [hi_eq]
            by_cases hbase : (t &&& i) = t ∧ t >>> (b + 1) = i >>> (b + 1)
            · have hc3 : ((t &&& i) == t && (t >>> (b + 1)) == (i >>> (b + 1))) = true := by simp [hbase.1, hbase.2]
              cases htb_t : Nat.testBit t b
              · have hc1 : t >>> b ≠ i >>> b := fun hc => by have := (hbit_eq t i b).mp hc b le_rfl; simp [htb_t, htb] at this
                have hc2a : t &&& (i - 2 ^ b) = t := by
                  apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and, hi_sub j]
                  have := congrArg (fun z => Nat.testBit z j) hbase.1; rw [Nat.testBit_and] at this
                  split_ifs with hjb
                  · subst hjb; simp only [htb_t, Bool.false_and]
                  · exact this
                have hc2b : t >>> b = (i - 2 ^ b) >>> b := (hbit_eq t (i - 2 ^ b) b).mpr fun j hj => by
                  rw [hi_sub j]; split_ifs with hjb
                  · subst hjb; exact htb_t
                  · exact (hbit_eq t i (b + 1)).mp hbase.2 j (by omega)
                rw [hc3, beq_false_of_ne hc1, hc2a, hc2b]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Nat.zero_add]
              · have hc1b : t >>> b = i >>> b := (hbit_eq t i b).mpr fun j hj => by
                  by_cases hjb : j = b
                  · subst hjb; exact htb.symm ▸ htb_t
                  · exact (hbit_eq t i (b + 1)).mp hbase.2 j (by omega)
                have hc2a : t &&& (i - 2 ^ b) ≠ t := fun hc => by
                  have := congrArg (fun z => Nat.testBit z b) hc; rw [Nat.testBit_and, hi_sub b] at this; simp [htb_t] at this
                rw [hc3, hbase.1, hc1b, beq_false_of_ne hc2a]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.add_zero]
            · have hc3 : ((t &&& i) == t && (t >>> (b + 1)) == (i >>> (b + 1))) = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_cases h1 : (t &&& i) = t
                · exact Or.inr (fun h2 => hbase ⟨h1, h2⟩)
                · exact Or.inl h1
              have hc1 : ((t &&& i) == t && (t >>> b) == (i >>> b)) = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_contra h; push Not at h; apply hbase; refine ⟨h.1, ?_⟩
                rw [Nat.shiftRight_add, Nat.shiftRight_add, h.2]
              have hc2 : ((t &&& (i - 2 ^ b)) == t && (t >>> b) == ((i - 2 ^ b) >>> b)) = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                by_contra h; push Not at h; apply hbase; constructor
                · apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
                  have := congrArg (fun z => Nat.testBit z j) h.1; rw [Nat.testBit_and, hi_sub j] at this
                  split_ifs at this with hjb
                  · subst hjb; simp only [htb, Bool.and_true]
                  · exact this
                · exact (hbit_eq t i (b + 1)).mpr fun j hj => by
                    have h1 := (hbit_eq t (i - 2 ^ b) b).mp h.2 j (by omega)
                    rw [hi_sub j] at h1; simp only [show ¬ j = b by omega, ↓reduceIte] at h1; exact h1
              simp [hc1, hc2, hc3]
          · simp only [htb, Bool.false_eq_true, ↓reduceIte, add_zero]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hbi : Nat.testBit i b = false := Bool.eq_false_iff.mpr htb
            have hiff : ((t &&& i) == t && (t >>> b) == (i >>> b)) = ((t &&& i) == t && (t >>> (b + 1)) == (i >>> (b + 1))) := by
              apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, beq_iff_eq]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [Nat.shiftRight_add, Nat.shiftRight_add, h2]⟩
              · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
                apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_shiftRight]
                cases j with
                | zero =>
                    have := congrArg (fun z => Nat.testBit z b) h1; rw [Nat.testBit_and, hbi, Bool.and_false] at this
                    simpa [hbi] using this.symm
                | succ j' =>
                    have := congrArg (fun z => Nat.testBit z j') h2
                    simpa [Nat.testBit_shiftRight, Nat.add_assoc, Nat.add_comm 1 j'] using this
            simp only [hiff]
        have hs := hstep (fun i hi => by rw [hsplit i hi]; exact lt_trans (hsub_le i hi) (by decide))
        exact ⟨hs.1, fun i hi => by dsimp only [sosLoopW]; rw [hs.2 i hi, hsplit i hi]⟩
  rw [sos12W_eq_loop]
  obtain ⟨hlt, hl⟩ := hinv 12 le_rfl
  refine ⟨hlt, fun i hi => ?_⟩
  rw [hl i hi]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < 2 ^ 12 := Finset.mem_range.mp ht
  have h1 : t >>> 12 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt ht'
  have h2 : i >>> 12 = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hi
  simp only [h1, h2, beq_self_eq_true, Bool.and_true]

theorem allLanesLtMask12_sound {bits w : Nat} (_hb : bits ≤ 64)
    (h : allLanesLtMask12 (repLane2 ((1 <<< 64) - (1 <<< bits)) 12) w = true) :
    w < 2 ^ (64 * 2 ^ 12) ∧ ∀ i < 2 ^ 12, laneGet w i < 2 ^ bits := by
  unfold allLanesLtMask12 totBits12 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at h
  have h262 : (262144 : Nat) = 64 * 2 ^ 12 := rfl
  rw [h262] at h
  refine ⟨h.1, fun i hi => ?_⟩
  apply lt_two_pow_of_testBit; intro k hk
  by_cases hk64 : k < 64
  · rw [testBit_laneGet_eq _ i k hk64]
    have h0 := congrArg (fun x => Nat.testBit x (64 * i + k)) h.2
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    have hm_lt : 2 ^ 64 - 2 ^ bits < 2 ^ 64 := by have := Nat.two_pow_pos bits; omega
    have hm1 : Nat.testBit (repLane2 (2 ^ 64 - 2 ^ bits) 12) (64 * i + k) = true := by
      rw [← testBit_laneGet_eq _ i k hk64, (repLane2_spec 12 hm_lt).2 i hi]
      have hdiv : (2 ^ 64 - 2 ^ bits) = 2 ^ k * (2 ^ (64 - k) - 1) + (2 ^ k - 2 ^ bits) := by
        have h1 : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
        have h2 : 2 ^ bits ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) hk
        have h3 : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        rw [Nat.mul_sub, Nat.mul_one, h1]; omega
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, hdiv,
        Nat.mul_add_div (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (by have := Nat.two_pow_pos k; have := Nat.two_pow_pos bits; omega), Nat.add_zero]
      have hev : 2 ^ (64 - k) = 2 * 2 ^ (63 - k) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [hev]; have := Nat.two_pow_pos (63 - k); omega
    rw [hm1, Bool.and_true] at h0; exact h0
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 64))
      (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))

def swapBitsNat (i j m : Nat) : Nat :=
  let bi := Nat.testBit m i; let bj := Nat.testBit m j
  if bi == bj then m else (m ^^^ (1 <<< i)) ^^^ (1 <<< j)

theorem testBit_swapBitsNat {i j m k : Nat} (hij : i ≠ j) :
    Nat.testBit (swapBitsNat i j m) k =
      if k = i then Nat.testBit m j else if k = j then Nat.testBit m i else Nat.testBit m k := by
  unfold swapBitsNat
  cases hi : Nat.testBit m i <;> cases hj : Nat.testBit m j <;>
    simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, beq_iff_eq,
      Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] <;>
    (by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all [Ne.symm])

theorem swapBitsNat_lt {i j m : Nat} (hi : i < 12) (hj : j < 12) (hm : m < 2 ^ 12) :
    swapBitsNat i j m < 2 ^ 12 := by
  unfold swapBitsNat; dsimp only []; split_ifs
  · exact hm
  · apply lt_two_pow_of_testBit; intro k hk
    simp only [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, show ¬ i = k by omega, show ¬ j = k by omega,
      decide_false, Bool.xor_false]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega : 0 < 2) hk))

theorem dswapPair12_eq {i j : Nat} (hij : i < j) (hj : j < 12) :
    dswapPair12 i j = (m10Pair12 i j, dPair12 i j) := by
  unfold dswapPair12 m10Pair12 dPair12
  have hi11 : i < 11 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | rfl

private theorem testBit_m10Pair12 {i j pos : Nat} (hij : i < j) (hj : j < 12) :
    Nat.testBit (m10Pair12 i j) pos =
      (decide (pos < 64 * 2 ^ 12) && Nat.testBit (pos / 64) i && !Nat.testBit (pos / 64) j) := by
  unfold m10Pair12
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, testBit_lowMaskPow2 hj]
  have h2i : 0 < 2 ^ i := Nat.two_pow_pos i
  by_cases hge : 64 * 2 ^ i ≤ pos
  · simp only [hge, decide_true, Bool.true_and, testBit_lowMaskPow2 (by omega : i < 12)]
    have hdiv : (pos - 64 * 2 ^ i) / 64 = pos / 64 - 2 ^ i := by omega
    have hlt_imp : pos < 64 * 2 ^ 12 → pos - 64 * 2 ^ i < 64 * 2 ^ 12 := by omega
    have hflip : (!Nat.testBit (pos / 64 - 2 ^ i) i) = Nat.testBit (pos / 64) i := by
      have hpi : 2 ^ i ≤ pos / 64 := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hs : (pos / 64 - 2 ^ i) / 2 ^ i + 1 = (pos / 64) / 2 ^ i := by
        rw [show pos / 64 - 2 ^ i = pos / 64 - 2 ^ i * 1 by omega, Nat.sub_mul_div]
        have := (Nat.le_div_iff_mul_le h2i).mpr (by omega : 1 * 2 ^ i ≤ pos / 64); omega
      cases h : decide ((pos / 64) / 2 ^ i % 2 = 1) <;> simp_all <;> omega
    by_cases hp : pos < 64 * 2 ^ 12
    · simp only [hp, hlt_imp hp, decide_true, Bool.true_and, hdiv, hflip]
    · simp only [hp, decide_false, Bool.false_and, Bool.and_false]
  · simp only [hge, decide_false, Bool.false_and]
    have h0 : Nat.testBit (pos / 64) i = false := Nat.testBit_lt_two_pow (by omega : pos / 64 < 2 ^ i)
    simp only [h0, Bool.and_false, Bool.false_and]

private theorem testBit_add_bit {a i k : Nat} (hai : Nat.testBit a i = false) :
    Nat.testBit (a + 2 ^ i) k = (decide (k = i) || Nat.testBit a k) := by
  have heq : a + 2 ^ i = a ||| (1 <<< i) := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    have h2i := Nat.two_pow_pos i
    by_cases hb : b < i
    · have hp : 2 ^ i = 2 ^ b * (2 * 2 ^ (i - b - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [hp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]
      simp [show ¬ i = b by omega]
    · by_cases hbe : b = i
      · subst hbe; rw [show a + 2 ^ b = a + 2 ^ b * 1 by omega, Nat.add_mul_div_left _ _ h2i]
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hai
        simp [show (a / 2 ^ b + 1) % 2 = 1 by omega]
      · have hp : 2 ^ b = 2 ^ i * 2 ^ (b - i) := by rw [← Nat.pow_add]; congr 1; omega
        have hp2 : 2 ^ (b - i) = 2 * 2 ^ (b - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        rw [hp, ← Nat.div_div_eq_div_mul, show a + 2 ^ i = a + 2 ^ i * 1 by omega,
          Nat.add_mul_div_left _ _ h2i, hp2, ← Nat.div_div_eq_div_mul]
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hai
        rw [show (a / 2 ^ i + 1) / 2 = (a / 2 ^ i) / 2 by omega]
        simp only [show ¬ i = b by omega, decide_false, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq,
          hp, hp2, ← Nat.div_div_eq_div_mul]
  rw [heq, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    show decide (i = k) = decide (k = i) by simp [eq_comm], Bool.or_comm]

theorem dswapW_spec {i j x : Nat} (hij : i < j) (hj : j < 12) (hx : x < 2 ^ (64 * 2 ^ 12)) :
    let y := dswapW (m10Pair12 i j) (dPair12 i j) x
    y < 2 ^ (64 * 2 ^ 12) ∧
    ∀ m < 2 ^ 12, laneGet y m = laneGet x (swapBitsNat i j m) := by
  intro y
  have h2i : 0 < 2 ^ i := Nat.two_pow_pos i
  have h2j : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega) hij
  have hdp : dPair12 i j = 64 * (2 ^ j - 2 ^ i) := by unfold dPair12; simp only [Nat.shiftLeft_eq]; omega
  have htb : ∀ pos, Nat.testBit y pos =
      if pos < 64 * 2 ^ 12 then
        if Nat.testBit (pos / 64) i = true ∧ Nat.testBit (pos / 64) j = false then
          Nat.testBit x (pos + 64 * (2 ^ j - 2 ^ i))
        else if Nat.testBit (pos / 64) i = false ∧ Nat.testBit (pos / 64) j = true then
          Nat.testBit x (pos - 64 * (2 ^ j - 2 ^ i))
        else Nat.testBit x pos
      else false := by
    intro pos
    dsimp only [y, dswapW]
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, testBit_m10Pair12 hij hj, hdp]
    by_cases hp : pos < 64 * 2 ^ 12
    · simp only [hp, decide_true, Bool.true_and, ↓reduceIte]
      by_cases h10 : Nat.testBit (pos / 64) i = true ∧ Nat.testBit (pos / 64) j = false
      · have h_hi_false : (decide (64 * (2 ^ j - 2 ^ i) ≤ pos) &&
            (((x.testBit (64 * (2 ^ j - 2 ^ i) + (pos - 64 * (2 ^ j - 2 ^ i))) ^^
               x.testBit (pos - 64 * (2 ^ j - 2 ^ i))) &&
              (decide (pos - 64 * (2 ^ j - 2 ^ i) < 64 * 2 ^ 12) &&
               ((pos - 64 * (2 ^ j - 2 ^ i)) / 64).testBit i &&
               !((pos - 64 * (2 ^ j - 2 ^ i)) / 64).testBit j)))) = false := by
          by_cases hge : 64 * (2 ^ j - 2 ^ i) ≤ pos
          · have hq : (pos - 64 * (2 ^ j - 2 ^ i)) / 64 = pos / 64 - (2 ^ j - 2 ^ i) := by omega
            have hbi : Nat.testBit (pos / 64 - (2 ^ j - 2 ^ i)) i = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h10
              have hdiv_d : 2 ^ j - 2 ^ i = 2 ^ i * (2 * 2 ^ (j - i - 1) - 1) := by
                have h1 : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                rw [Nat.mul_sub, Nat.mul_one, h1]
              rw [hdiv_d, Nat.sub_mul_div]
              have hge_d : 2 * 2 ^ (j - i - 1) - 1 ≤ pos / 64 / 2 ^ i := (Nat.le_div_iff_mul_le h2i).mpr (by rw [Nat.mul_comm, ← hdiv_d]; omega)
              have h2ji := Nat.two_pow_pos (j - i - 1); omega
            simp [hge, hq, hbi]
          · simp [hge]
        simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_m10Pair12 hij hj,
          h_hi_false, Bool.xor_false, h10.1, h10.2, Bool.not_false, Bool.and_true,
          Nat.add_comm (64 * (2 ^ j - 2 ^ i)) pos]
        cases x.testBit pos <;> cases x.testBit (pos + 64 * (2 ^ j - 2 ^ i)) <;> rfl
      · by_cases h01 : Nat.testBit (pos / 64) i = false ∧ Nat.testBit (pos / 64) j = true
        · have hpj : 2 ^ j ≤ pos / 64 := by by_contra hlt; have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt); simp [this] at h01
          have hge : 64 * (2 ^ j - 2 ^ i) ≤ pos := by omega
          have hq : (pos - 64 * (2 ^ j - 2 ^ i)) / 64 = pos / 64 - (2 ^ j - 2 ^ i) := by omega
          have hbi : Nat.testBit (pos / 64 - (2 ^ j - 2 ^ i)) i = true := by
            have h1 := h01.1; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h1
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
            have hdiv_d : 2 ^ j - 2 ^ i = 2 ^ i * (2 * 2 ^ (j - i - 1) - 1) := by
              have h2 : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
              rw [Nat.mul_sub, Nat.mul_one, h2]
            rw [hdiv_d, Nat.sub_mul_div]
            have hge_d : 2 * 2 ^ (j - i - 1) - 1 ≤ pos / 64 / 2 ^ i := (Nat.le_div_iff_mul_le h2i).mpr (by rw [Nat.mul_comm, ← hdiv_d]; omega)
            have h2ji := Nat.two_pow_pos (j - i - 1); omega
          have hbj : Nat.testBit (pos / 64 - (2 ^ j - 2 ^ i)) j = false := by
            have h1 := h01.1; have h2 := h01.2
            have heq : (pos / 64 - 2 ^ j) + 2 ^ i = pos / 64 - (2 ^ j - 2 ^ i) := by omega
            rw [← heq, testBit_add_bit (by
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h1 ⊢
              have hd : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
              rw [hd, Nat.sub_mul_div]
              have hge_j : 2 * 2 ^ (j - i - 1) ≤ pos / 64 / 2 ^ i := (Nat.le_div_iff_mul_le h2i).mpr (by rw [Nat.mul_comm, ← hd]; exact hpj)
              rw [show (pos / 64 / 2 ^ i - 2 * 2 ^ (j - i - 1)) % 2 = pos / 64 / 2 ^ i % 2 by omega]; exact h1)]
            simp only [show ¬ j = i by omega, decide_false, Bool.false_or]
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h2
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not,
              show pos / 64 - 2 ^ j = pos / 64 - 2 ^ j * 1 by omega, Nat.sub_mul_div]
            have := (Nat.le_div_iff_mul_le (by omega : 0 < 2 ^ j)).mpr (by omega : 1 * 2 ^ j ≤ pos / 64); omega
          have hadd_sub : 64 * (2 ^ j - 2 ^ i) + (pos - 64 * (2 ^ j - 2 ^ i)) = pos := by omega
          simp only [h01, Bool.false_and, Bool.and_false, Bool.xor_false,
            Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_m10Pair12 hij hj,
            hge, decide_true, Bool.true_and, show pos - 64 * (2 ^ j - 2 ^ i) < 64 * 2 ^ 12 by omega,
            hq, hbi, hbj, Bool.not_false, Bool.and_true, hadd_sub]
          cases x.testBit pos <;> cases x.testBit (pos - 64 * (2 ^ j - 2 ^ i)) <;> rfl
        · have hlo : (Nat.testBit (pos / 64) i && !Nat.testBit (pos / 64) j) = false := by
            cases hi : Nat.testBit (pos / 64) i <;> cases hj' : Nat.testBit (pos / 64) j
            · rfl
            · rfl
            · exact False.elim (h10 ⟨hi, hj'⟩)
            · rfl
          have hhi : (decide (64 * (2 ^ j - 2 ^ i) ≤ pos) &&
              (((x.testBit (64 * (2 ^ j - 2 ^ i) + (pos - 64 * (2 ^ j - 2 ^ i))) ^^
                 x.testBit (pos - 64 * (2 ^ j - 2 ^ i))) &&
                (decide (pos - 64 * (2 ^ j - 2 ^ i) < 64 * 2 ^ 12) &&
                 ((pos - 64 * (2 ^ j - 2 ^ i)) / 64).testBit i &&
                 !((pos - 64 * (2 ^ j - 2 ^ i)) / 64).testBit j)))) = false := by
            by_cases hge : 64 * (2 ^ j - 2 ^ i) ≤ pos
            · have hq : (pos - 64 * (2 ^ j - 2 ^ i)) / 64 = pos / 64 - (2 ^ j - 2 ^ i) := by omega
              cases hi' : Nat.testBit (pos / 64) i <;> cases hj' : Nat.testBit (pos / 64) j
              · have hne : ¬ (Nat.testBit (pos / 64 - (2 ^ j - 2 ^ i)) i = true ∧ Nat.testBit (pos / 64 - (2 ^ j - 2 ^ i)) j = false) := by
                  rintro ⟨ha, hb⟩
                  have h1 : (pos / 64 - (2 ^ j - 2 ^ i)) + 2 ^ j = (pos / 64) + 2 ^ i := by omega
                  have h2 := congrArg (fun z => Nat.testBit z j) h1
                  rw [testBit_add_bit hb, testBit_add_bit hi'] at h2; simp [show ¬ j = i by omega, hj'] at h2
                simp only [hge, decide_true, Bool.true_and, hq]
                cases h1 : (pos / 64 - (2 ^ j - 2 ^ i)).testBit i <;> cases h2 : (pos / 64 - (2 ^ j - 2 ^ i)).testBit j
                · simp only [Bool.false_and, Bool.and_false]
                · simp only [Bool.false_and, Bool.and_false]
                · exact absurd ⟨h1, h2⟩ hne
                · simp only [Bool.not_true, Bool.and_false]
              · exact absurd ⟨hi', hj'⟩ h01
              · exact absurd ⟨hi', hj'⟩ h10
              · have hbi : Nat.testBit (pos / 64 - (2 ^ j - 2 ^ i)) i = false := by
                  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hi'
                  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
                  have hdiv_d : 2 ^ j - 2 ^ i = 2 ^ i * (2 * 2 ^ (j - i - 1) - 1) := by
                    have h2 : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
                    rw [Nat.mul_sub, Nat.mul_one, h2]
                  rw [hdiv_d, Nat.sub_mul_div]
                  have hge_d : 2 * 2 ^ (j - i - 1) - 1 ≤ pos / 64 / 2 ^ i := (Nat.le_div_iff_mul_le h2i).mpr (by rw [Nat.mul_comm, ← hdiv_d]; omega)
                  have h2ji := Nat.two_pow_pos (j - i - 1); omega
                simp [hge, hq, hbi]
            · simp [hge]
          simp only [h10, h01, ↓reduceIte, hlo, Bool.and_false, Bool.xor_false,
            Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_m10Pair12 hij hj, hhi]
    · simp only [hp, decide_false, Bool.false_and, Bool.and_false, Bool.xor_false, ↓reduceIte]
      have hx0 : Nat.testBit x pos = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))
      have hx1 : (decide (64 * (2 ^ j - 2 ^ i) ≤ pos) &&
          (((x.testBit (64 * (2 ^ j - 2 ^ i) + (pos - 64 * (2 ^ j - 2 ^ i))) ^^
             x.testBit (pos - 64 * (2 ^ j - 2 ^ i))) &&
            (decide (pos - 64 * (2 ^ j - 2 ^ i) < 64 * 2 ^ 12) &&
             ((pos - 64 * (2 ^ j - 2 ^ i)) / 64).testBit i &&
             !((pos - 64 * (2 ^ j - 2 ^ i)) / 64).testBit j)))) = false := by
        by_cases hge : 64 * (2 ^ j - 2 ^ i) ≤ pos
        · by_cases hlt : pos - 64 * (2 ^ j - 2 ^ i) < 64 * 2 ^ 12
          · have hbj : Nat.testBit ((pos - 64 * (2 ^ j - 2 ^ i)) / 64) j = true := by
              set q := (pos - 64 * (2 ^ j - 2 ^ i)) / 64
              have hq_lo : 2 ^ 12 - (2 ^ j - 2 ^ i) ≤ q := by omega
              have hq_hi : q < 2 ^ 12 := by omega
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
              have h12 : 2 ^ 12 = 2 ^ j * (2 * 2 ^ (11 - j)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
              have hqd : q / 2 ^ j = 2 * 2 ^ (11 - j) - 1 := by
                have : (2 * 2 ^ (11 - j) - 1) * 2 ^ j = 2 ^ 12 - 2 ^ j := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← h12]
                have h1 : 2 * 2 ^ (11 - j) - 1 ≤ q / 2 ^ j := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
                have h2 : q / 2 ^ j < 2 * 2 ^ (11 - j) := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm, ← h12]; exact hq_hi)
                omega
              rw [hqd]; have := Nat.two_pow_pos (11 - j); omega
            simp [hge, hbj]
          · simp only [hge, hlt, decide_false, Bool.false_and, Bool.and_false]
        · simp only [hge, decide_false, Bool.false_and]
      simp only [hx0, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_m10Pair12 hij hj, hx1, Bool.xor_false]
  refine ⟨lt_two_pow_of_testBit (fun pos hpos => by rw [htb pos]; simp only [show ¬ pos < 64 * 2 ^ 12 by omega, ↓reduceIte]), fun m hm => ?_⟩
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hkl : k < 64
  · rw [testBit_laneGet_eq _ m k hkl, testBit_laneGet_eq _ (swapBitsNat i j m) k hkl, htb (64 * m + k)]
    have hlt : 64 * m + k < 64 * 2 ^ 12 := by omega
    have hdiv : (64 * m + k) / 64 = m := by omega
    simp only [hlt, ↓reduceIte, hdiv]
    by_cases h10 : Nat.testBit m i = true ∧ Nat.testBit m j = false
    · have hsw : swapBitsNat i j m = m + (2 ^ j - 2 ^ i) := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [testBit_swapBitsNat (by omega)]
        have hmi : 2 ^ i ≤ m := by by_contra hlt; have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt); simp [this] at h10
        have heq : (m - 2 ^ i) + 2 ^ j = m + (2 ^ j - 2 ^ i) := by omega
        have hsub_tb : ∀ c, Nat.testBit (m - 2 ^ i) c = if c = i then false else Nat.testBit m c := fun c => by
          have hnb : Nat.testBit (m - 2 ^ i) i = false := by
            have h1 := h10.1; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h1
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, show m - 2 ^ i = m - 2 ^ i * 1 by omega, Nat.sub_mul_div]
            have h1le : 1 ≤ m / 2 ^ i := (Nat.le_div_iff_mul_le h2i).mpr (by omega); omega
          have hadd := testBit_add_bit (a := m - 2 ^ i) (i := i) (k := c) hnb
          rw [Nat.sub_add_cancel hmi] at hadd
          by_cases hci : c = i
          · subst hci; simp only [↓reduceIte, hnb]
          · simp only [hci, decide_false, Bool.false_or, ↓reduceIte] at hadd ⊢; exact hadd.symm
        rw [← heq, testBit_add_bit (by rw [hsub_tb j]; simp only [show ¬ j = i by omega, ↓reduceIte]; exact h10.2), hsub_tb b]
        by_cases h1 : b = i <;> by_cases h2 : b = j
        · omega
        · subst h1; simp only [h2, ↓reduceIte, decide_false, Bool.false_or, h10.2]
        · subst h2; simp only [h1, ↓reduceIte, decide_true, Bool.true_or, h10.1]
        · simp only [h1, h2, ↓reduceIte, decide_false, Bool.false_or]
      rw [ite_eq_left h10, hsw]; congr 1; rw [Nat.mul_add, Nat.add_right_comm]
    · by_cases h01 : Nat.testBit m i = false ∧ Nat.testBit m j = true
      · have hmj : 2 ^ j ≤ m := by by_contra hlt; have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt); simp [this] at h01
        have hsw : swapBitsNat i j m = m - (2 ^ j - 2 ^ i) := by
          apply Nat.eq_of_testBit_eq; intro b
          rw [testBit_swapBitsNat (by omega)]
          have heq : (m - 2 ^ j) + 2 ^ i = m - (2 ^ j - 2 ^ i) := by omega
          have hsub_tb : ∀ c, Nat.testBit (m - 2 ^ j) c = if c = j then false else Nat.testBit m c := fun c => by
            have hnb : Nat.testBit (m - 2 ^ j) j = false := by
              have h1 := h01.2; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h1
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, show m - 2 ^ j = m - 2 ^ j * 1 by omega, Nat.sub_mul_div]
              have h1le : 1 ≤ m / 2 ^ j := (Nat.le_div_iff_mul_le (by omega : 0 < 2 ^ j)).mpr (by omega); omega
            have hadd := testBit_add_bit (a := m - 2 ^ j) (i := j) (k := c) hnb
            rw [Nat.sub_add_cancel hmj] at hadd
            by_cases hcj : c = j
            · subst hcj; simp only [↓reduceIte, hnb]
            · simp only [hcj, decide_false, Bool.false_or, ↓reduceIte] at hadd ⊢; exact hadd.symm
          rw [← heq, testBit_add_bit (by rw [hsub_tb i]; simp only [show ¬ i = j by omega, ↓reduceIte]; exact h01.1), hsub_tb b]
          by_cases h1 : b = i <;> by_cases h2 : b = j
          · omega
          · subst h1; simp only [h2, ↓reduceIte, decide_true, Bool.true_or, h01.2]
          · subst h2; simp only [h1, ↓reduceIte, decide_false, Bool.false_or, h01.1]
          · simp only [h1, h2, ↓reduceIte, decide_false, Bool.false_or]
        rw [ite_eq_right h10, ite_eq_left h01, hsw]
        have hdd : 2 ^ j - 2 ^ i ≤ m := by omega
        have hle1 : 64 * (2 ^ j - 2 ^ i) ≤ 64 * m := Nat.mul_le_mul_left 64 hdd
        congr 1; rw [Nat.sub_add_comm hle1, ← Nat.mul_sub]
      · have hsw : swapBitsNat i j m = m := by
          unfold swapBitsNat; cases hi' : Nat.testBit m i <;> cases hj' : Nat.testBit m j
          · simp only [beq_self_eq_true, ↓reduceIte]
          · exact absurd ⟨hi', hj'⟩ h01
          · exact absurd ⟨hi', hj'⟩ h10
          · simp only [beq_self_eq_true, ↓reduceIte]
        rw [ite_eq_right h10, ite_eq_right h01, hsw]
  · have hge : 64 ≤ k := by omega
    have h0 := fun z => Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt z (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega : 0 < 2) hge))
    simp only [laneGet, laneMod, h0]

end C100a
