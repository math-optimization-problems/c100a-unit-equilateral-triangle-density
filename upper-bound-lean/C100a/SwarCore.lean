module

/-!
# Borrow-Free 64-Lane SWAR-in-GMP Sum-Over-Subsets Kernel (`C_100a v2`)

Packs 64 unsigned 64-bit lanes into a single 4096-bit GMP `Nat` (each lane bounded strictly
below `2^63` via `laneBias = 2^62`), enabling:
1. Lane-exact parallel addition (`a + b`) and subtraction (`a - b`) in ONE GMP op.
2. Borrow-free parallel `≤ lim` across all 64 lanes simultaneously in ONE GMP subtraction + bitwise mask:
   `((limitVec lim - w) ||| forbHigh) &&& highBitsMask == highBitsMask`
   iff for every `i < 64`, either bit `64*i + 63` of `forbHigh` is `1` (triangle-forbidden)
   or `laneGet w i ≤ lim`.
-/

@[expose] public section

namespace C100a

def laneBits : Nat := 64
def laneMod : Nat := 2 ^ 64
def laneHalf : Nat := 2 ^ 63
def laneBias : Nat := 2 ^ 62

/-- Extract lane `i` (64-bit unsigned integer) from a packed 4096-bit `Nat`. -/
def laneGet (w i : Nat) : Nat :=
  (w >>> (64 * i)) % laneMod

/-- Repeat a 64-bit constant `v` across `n` adjacent 64-bit lanes. -/
def repLane (v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => v + (repLane v n <<< 64)

def highBitsMask : Nat := repLane laneHalf 64

def limitVec (lim : Nat) : Nat := repLane (laneHalf + lim) 64

/-- Borrow-free 64-lane parallel check: every non-forbidden lane `i < 64` has `laneGet w i ≤ lim`. -/
def swarCheck64 (w forbHigh lim : Nat) : Bool :=
  decide (lim < laneHalf) &&
  ((((limitVec lim - w) ||| forbHigh) &&& highBitsMask) == highBitsMask)

private theorem laneMod_pos : 0 < laneMod := Nat.two_pow_pos 64

private theorem laneGet_zero (w : Nat) : laneGet w 0 = w % 2 ^ 64 := by
  simp [laneGet, laneMod]

private theorem laneGet_succ (w i : Nat) : laneGet w (i + 1) = laneGet (w / 2 ^ 64) i := by
  simp only [laneGet, laneMod, Nat.shiftRight_eq_div_pow]
  rw [show 64 * (i + 1) = 64 + 64 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]

private theorem testBit_laneGet (w i k : Nat) (hk : k < 64) :
    Nat.testBit (laneGet w i) k = Nat.testBit w (64 * i + k) := by
  simp only [laneGet, laneMod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hk,
    decide_true, Bool.true_and]

private theorem div_two_pow64_lt {a m : Nat} (ha : a < 2 ^ (64 * (m + 1))) :
    a / 2 ^ 64 < 2 ^ (64 * m) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64), ← Nat.pow_add]
  have heq : 64 * m + 64 = 64 * (m + 1) := by omega
  rwa [heq]

theorem repLane_lt (v n : Nat) (hv : v < 2 ^ 64) : repLane v n < 2 ^ (64 * n) := by
  induction n with
  | zero => change 0 < 2 ^ (64 * 0); decide
  | succ m ihm =>
    unfold repLane
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ (64 * (m + 1)) = 2 ^ (64 * m) * 2 ^ 64 := by
      rw [show 64 * (m + 1) = 64 * m + 64 by omega, Nat.pow_add]
    rw [hpow]
    have h1 : (repLane v m + 1) * 2 ^ 64 ≤ 2 ^ (64 * m) * 2 ^ 64 :=
      Nat.mul_le_mul_right _ ihm
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

theorem laneGet_repLane (v : Nat) (hv : v < 2 ^ 64) :
    ∀ (n i : Nat), i < n → laneGet (repLane v n) i = v := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    unfold repLane
    rw [Nat.shiftLeft_eq]
    cases i with
    | zero =>
      rw [laneGet_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    | succ j =>
      rw [laneGet_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64),
        Nat.div_eq_of_lt hv, Nat.zero_add]
      exact ih j (by omega)

theorem le_of_laneGet_le :
    ∀ (n a b : Nat), a < 2 ^ (64 * n) → b < 2 ^ (64 * n) →
      (∀ j < n, laneGet b j ≤ laneGet a j) → b ≤ a := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb _
    simp at ha hb
    omega
  | succ m ih =>
    intro a b ha hb hle
    have h0 : b % 2 ^ 64 ≤ a % 2 ^ 64 := by
      simpa [laneGet_zero] using hle 0 (by omega)
    have hdiv : b / 2 ^ 64 ≤ a / 2 ^ 64 :=
      ih (a / 2 ^ 64) (b / 2 ^ 64) (div_two_pow64_lt ha) (div_two_pow64_lt hb)
        (fun j hj => by simpa [laneGet_succ] using hle (j + 1) (by omega))
    have ha_dm := Nat.div_add_mod a (2 ^ 64)
    have hb_dm := Nat.div_add_mod b (2 ^ 64)
    have hmul : 2 ^ 64 * (b / 2 ^ 64) ≤ 2 ^ 64 * (a / 2 ^ 64) := Nat.mul_le_mul_left _ hdiv
    omega

/-- Exact lane-wise addition without inter-lane carry:
if `laneGet a j + laneGet b j < 2^64` for every `j < n`, then `laneGet (a + b) i = laneGet a i + laneGet b i`
and `a + b < 2^(64*n)`. -/
theorem laneGet_add_no_carry :
    ∀ (n a b : Nat), a < 2 ^ (64 * n) → b < 2 ^ (64 * n) →
      (∀ j < n, laneGet a j + laneGet b j < 2 ^ 64) →
      a + b < 2 ^ (64 * n) ∧ ∀ i < n, laneGet (a + b) i = laneGet a i + laneGet b i := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb _
    simp at ha hb
    refine ⟨by omega, fun i hi => by omega⟩
  | succ m ih =>
    intro a b ha hb hlt
    have h0 : a % 2 ^ 64 + b % 2 ^ 64 < 2 ^ 64 := by
      simpa [laneGet_zero] using hlt 0 (by omega)
    have hrec := ih (a / 2 ^ 64) (b / 2 ^ 64) (div_two_pow64_lt ha) (div_two_pow64_lt hb)
      (fun j hj => by simpa [laneGet_succ] using hlt (j + 1) (by omega))
    have ha_dm := Nat.div_add_mod a (2 ^ 64)
    have hb_dm := Nat.div_add_mod b (2 ^ 64)
    have hadd_eq : a + b = 2 ^ 64 * (a / 2 ^ 64 + b / 2 ^ 64) + (a % 2 ^ 64 + b % 2 ^ 64) := by
      rw [Nat.mul_add]; omega
    have hbound : a + b < 2 ^ (64 * (m + 1)) := by
      have hpow : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, hadd_eq]
      have h1 : 2 ^ 64 * (a / 2 ^ 64 + b / 2 ^ 64 + 1) ≤ 2 ^ 64 * 2 ^ (64 * m) :=
        Nat.mul_le_mul_left _ hrec.1
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    refine ⟨hbound, fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [laneGet_zero, laneGet_zero, laneGet_zero, hadd_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    | succ j =>
      have hdiv_add : (a + b) / 2 ^ 64 = a / 2 ^ 64 + b / 2 ^ 64 := by
        rw [hadd_eq, Nat.mul_add_div (Nat.two_pow_pos 64), Nat.div_eq_of_lt h0, Nat.add_zero]
      rw [laneGet_succ, laneGet_succ, laneGet_succ, hdiv_add]
      exact hrec.2 j (by omega)

/-- Exact lane-wise subtraction without inter-lane borrow:
if every lane `j < n` satisfies `laneGet b j ≤ laneGet a j` and `a, b < 2^(64*n)`,
then `laneGet (a - b) i = laneGet a i - laneGet b i` for every `i < n`. -/
theorem laneGet_sub_no_borrow :
    ∀ (n a b : Nat), a < 2 ^ (64 * n) → b < 2 ^ (64 * n) →
      (∀ j < n, laneGet b j ≤ laneGet a j) →
      ∀ i < n, laneGet (a - b) i = laneGet a i - laneGet b i := by
  intro n
  induction n with
  | zero => intro a b _ _ _ i hi; omega
  | succ m ih =>
    intro a b ha hb hle i hi
    have h0 : b % 2 ^ 64 ≤ a % 2 ^ 64 := by
      simpa [laneGet_zero] using hle 0 (by omega)
    have hdiv_le : b / 2 ^ 64 ≤ a / 2 ^ 64 :=
      le_of_laneGet_le m (a / 2 ^ 64) (b / 2 ^ 64) (div_two_pow64_lt ha) (div_two_pow64_lt hb)
        (fun j hj => by simpa [laneGet_succ] using hle (j + 1) (by omega))
    have ha_dm := Nat.div_add_mod a (2 ^ 64)
    have hb_dm := Nat.div_add_mod b (2 ^ 64)
    have hsub_eq : a - b = 2 ^ 64 * (a / 2 ^ 64 - b / 2 ^ 64) + (a % 2 ^ 64 - b % 2 ^ 64) := by
      have h1 : 2 ^ 64 * (b / 2 ^ 64) ≤ 2 ^ 64 * (a / 2 ^ 64) := Nat.mul_le_mul_left _ hdiv_le
      rw [Nat.mul_sub]
      omega
    have hrem_lt : a % 2 ^ 64 - b % 2 ^ 64 < 2 ^ 64 := by
      have := Nat.mod_lt a (Nat.two_pow_pos 64)
      omega
    cases i with
    | zero =>
      rw [laneGet_zero, laneGet_zero, laneGet_zero, hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    | succ j =>
      have hdiv_sub : (a - b) / 2 ^ 64 = a / 2 ^ 64 - b / 2 ^ 64 := by
        rw [hsub_eq, Nat.mul_add_div (Nat.two_pow_pos 64), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      rw [laneGet_succ, laneGet_succ, laneGet_succ, hdiv_sub]
      exact ih (a / 2 ^ 64) (b / 2 ^ 64) (div_two_pow64_lt ha) (div_two_pow64_lt hb)
        (fun k hk => by simpa [laneGet_succ] using hle (k + 1) (by omega)) j (by omega)

/-- Soundness of `swarCheck64`: if every lane of `w` is `< 2^63` and `w < 2^4096`, then
`swarCheck64 w forbHigh lim = true` implies that for every `i < 64`, either bit `64*i + 63` of
`forbHigh` is `true` (triangle-forbidden) or `laneGet w i ≤ lim`. -/
theorem swarCheck64_sound {w forbHigh lim : Nat}
    (hw_lt : w < 2 ^ (64 * 64)) (hw_lanes : ∀ i < 64, laneGet w i < laneHalf)
    (hok : swarCheck64 w forbHigh lim = true) :
    ∀ i < 64, Nat.testBit forbHigh (64 * i + 63) = true ∨ laneGet w i ≤ lim := by
  unfold swarCheck64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have ⟨hlim, hmask⟩ := hok
  have h263_264 : 2 ^ 63 + 2 ^ 63 = 2 ^ 64 := by decide
  have hv_lt : laneHalf + lim < 2 ^ 64 := by
    unfold laneHalf at hlim ⊢; omega
  have hlv_lt : limitVec lim < 2 ^ (64 * 64) := repLane_lt (laneHalf + lim) 64 hv_lt
  have hlv_lane : ∀ j < 64, laneGet (limitVec lim) j = laneHalf + lim :=
    fun j hj => laneGet_repLane (laneHalf + lim) hv_lt 64 j hj
  have hsub_lane : ∀ i < 64, laneGet (limitVec lim - w) i = laneHalf + lim - laneGet w i := by
    intro i hi
    have hle : ∀ j < 64, laneGet w j ≤ laneGet (limitVec lim) j := fun j hj => by
      rw [hlv_lane j hj]; have := hw_lanes j hj; omega
    rw [laneGet_sub_no_borrow 64 (limitVec lim) w hlv_lt hw_lt hle i hi, hlv_lane i hi]
  intro i hi
  have htb := congrArg (fun x => Nat.testBit x (64 * i + 63)) hmask
  rw [Nat.testBit_and, Nat.testBit_or] at htb
  have hhb : Nat.testBit highBitsMask (64 * i + 63) = true := by
    rw [← testBit_laneGet highBitsMask i 63 (by omega)]
    unfold highBitsMask
    have hh_lt : laneHalf < 2 ^ 64 := by unfold laneHalf; omega
    rw [laneGet_repLane laneHalf hh_lt 64 i hi]
    unfold laneHalf
    decide
  rw [hhb, Bool.and_true, Bool.or_eq_true] at htb
  cases htb with
  | inl hsub_bit =>
    right
    have hbit_lane : Nat.testBit (laneGet (limitVec lim - w) i) 63 = true := by
      rw [testBit_laneGet (limitVec lim - w) i 63 (by omega)]
      exact hsub_bit
    rw [hsub_lane i hi] at hbit_lane
    by_cases hle : laneGet w i ≤ lim
    · exact hle
    · exfalso
      have hgt : lim < laneGet w i := Nat.lt_of_not_ge hle
      have hlt63 : laneHalf + lim - laneGet w i < 2 ^ 63 := by
        have := hw_lanes i hi; unfold laneHalf at this ⊢; omega
      have hfalse : Nat.testBit (laneHalf + lim - laneGet w i) 63 = false :=
        Nat.testBit_lt_two_pow hlt63
      rw [hfalse] at hbit_lane
      exact Bool.false_ne_true hbit_lane
  | inr hforb => exact Or.inl hforb

/-- Generalized borrow-free 64-lane parallel check with per-lane variable upper-bound vector `limVec`
(where lane `i < 64` of `limVec` stores `2^63 + L_i` with `L_i < 2^63`). -/
def swarCheck64Vec (w forbHigh limVec : Nat) : Bool :=
  ((((limVec - w) ||| forbHigh) &&& highBitsMask) == highBitsMask)

/-- Soundness of `swarCheck64Vec`: if every lane `j < 64` has `laneGet w j < 2^63` and
`laneGet limVec j = 2^63 + limFn j` with `limFn j < 2^63`, then `swarCheck64Vec w forbHigh limVec = true`
implies `testBit forbHigh (64*i + 63) = true ∨ laneGet w i ≤ limFn i` for every `i < 64`. -/
theorem swarCheck64Vec_sound {w forbHigh limVec : Nat} {limFn : Nat → Nat}
    (hw_lt : w < 2 ^ (64 * 64)) (hw_lanes : ∀ i < 64, laneGet w i < laneHalf)
    (hlv_lt : limVec < 2 ^ (64 * 64)) (hlv_lanes : ∀ i < 64, laneGet limVec i = laneHalf + limFn i ∧ limFn i < laneHalf)
    (hok : swarCheck64Vec w forbHigh limVec = true) :
    ∀ i < 64, Nat.testBit forbHigh (64 * i + 63) = true ∨ laneGet w i ≤ limFn i := by
  unfold swarCheck64Vec at hok
  simp only [beq_iff_eq] at hok
  have hsub_lane : ∀ i < 64, laneGet (limVec - w) i = laneHalf + limFn i - laneGet w i := by
    intro i hi
    have hle : ∀ j < 64, laneGet w j ≤ laneGet limVec j := fun j hj => by
      rw [(hlv_lanes j hj).1]; have := hw_lanes j hj; omega
    rw [laneGet_sub_no_borrow 64 limVec w hlv_lt hw_lt hle i hi, (hlv_lanes i hi).1]
  intro i hi
  have htb := congrArg (fun x => Nat.testBit x (64 * i + 63)) hok
  rw [Nat.testBit_and, Nat.testBit_or] at htb
  have hhb : Nat.testBit highBitsMask (64 * i + 63) = true := by
    rw [← testBit_laneGet highBitsMask i 63 (by omega)]
    unfold highBitsMask
    have hh_lt : laneHalf < 2 ^ 64 := by decide
    rw [laneGet_repLane laneHalf hh_lt 64 i hi]
    unfold laneHalf; decide
  rw [hhb, Bool.and_true, Bool.or_eq_true] at htb
  cases htb with
  | inl hsub_bit =>
    right
    have hbit_lane : Nat.testBit (laneGet (limVec - w) i) 63 = true := by
      rw [testBit_laneGet (limVec - w) i 63 (by omega)]; exact hsub_bit
    rw [hsub_lane i hi] at hbit_lane
    by_cases hle : laneGet w i ≤ limFn i
    · exact hle
    · exfalso
      have hgt : limFn i < laneGet w i := Nat.lt_of_not_ge hle
      have hlt63 : laneHalf + limFn i - laneGet w i < 2 ^ 63 := by
        have := hw_lanes i hi; unfold laneHalf at this ⊢; omega
      rw [Nat.testBit_lt_two_pow hlt63] at hbit_lane
      exact Bool.false_ne_true hbit_lane
  | inr hforb => exact Or.inl hforb

/-! ## Arbitrary Power-of-Two Lane Width (`2^k` × 64-bit) SWAR-in-GMP Primitives -/

/-- Duplicate `x` `2^k` times at initial bit-stride `stride` (`k` shifts + ORs, `O(k)` GMP ops). -/
def dupPow2 : Nat → Nat → Nat → Nat
  | _, 0, x => x
  | stride, k + 1, x => dupPow2 (2 * stride) k (x ||| (x <<< stride))

/-- Repeat a 64-bit value `v` across `2^k` lanes via `k` doublings. -/
def repLane2 (v k : Nat) : Nat := dupPow2 64 k v

def capBiasVal : Nat := 2305843009213693952

/-- Generalized borrow-free `n`-lane parallel check with caller-supplied `hMask = repLane2 laneHalf k`. -/
def swarCheckVecFast (hMask w forbHigh limVec : Nat) : Bool :=
  ((((limVec - w) ||| forbHigh) &&& hMask) == hMask)

/-- Bitmask selecting all 64-bit lanes `i < 2^k` whose bit `b` (`b < k`) is `0`. -/
def lowMaskPow2 (k b : Nat) : Nat :=
  dupPow2 (128 <<< b) (k - 1 - b) ((1 <<< (64 <<< b)) - 1)

/-- High-bit (`64*i + 63`) mask for all lanes `i < 2^k` whose bit `b` (`b < k`) is `1`. -/
def bitHighPow2 (k b hMask : Nat) : Nat :=
  (lowMaskPow2 k b <<< (64 <<< b)) &&& hMask

/-- Single in-word Yates SOS butterfly along bit `b` (`m = lowMaskPow2 k b`, `sh = 64 <<< b`). -/
def sosStepW (m sh x : Nat) : Nat := x + ((x &&& m) <<< sh)

/-- Precomputed 12-bit (`4096`-lane, 262,144-bit) SWAR constants (built once in `.olean`). -/
def hMask12 : Nat := repLane2 laneHalf 12
def cbVec12 : Nat := repLane2 capBiasVal 12
def lm12_0 : Nat := lowMaskPow2 12 0
def lm12_1 : Nat := lowMaskPow2 12 1
def lm12_2 : Nat := lowMaskPow2 12 2
def lm12_3 : Nat := lowMaskPow2 12 3
def lm12_4 : Nat := lowMaskPow2 12 4
def lm12_5 : Nat := lowMaskPow2 12 5
def lm12_6 : Nat := lowMaskPow2 12 6
def lm12_7 : Nat := lowMaskPow2 12 7
def lm12_8 : Nat := lowMaskPow2 12 8
def lm12_9 : Nat := lowMaskPow2 12 9
def lm12_10 : Nat := lowMaskPow2 12 10
def lm12_11 : Nat := lowMaskPow2 12 11

def bh12List : List Nat :=
  [bitHighPow2 12 0 hMask12, bitHighPow2 12 1 hMask12, bitHighPow2 12 2 hMask12,
   bitHighPow2 12 3 hMask12, bitHighPow2 12 4 hMask12, bitHighPow2 12 5 hMask12,
   bitHighPow2 12 6 hMask12, bitHighPow2 12 7 hMask12, bitHighPow2 12 8 hMask12,
   bitHighPow2 12 9 hMask12, bitHighPow2 12 10 hMask12, bitHighPow2 12 11 hMask12]

/-- Precomputed bridge SWAR masks for `k = 6` (`P1`), `9` (`P0`), `11` (`P2`). -/
def hMask6 : Nat := repLane2 laneHalf 6
def rMask6 : Nat := repLane2 1 6
def ttbMask6 : Nat := repLane2 (3 * laneBias) 6
def bh6List : List Nat := (List.range 6).map fun b => bitHighPow2 6 b hMask6

def hMask9 : Nat := repLane2 laneHalf 9
def rMask9 : Nat := repLane2 1 9
def ttbMask9 : Nat := repLane2 (3 * laneBias) 9
def bh9List : List Nat := (List.range 9).map fun b => bitHighPow2 9 b hMask9

def hMask11 : Nat := repLane2 laneHalf 11
def rMask11 : Nat := repLane2 1 11
def ttbMask11 : Nat := repLane2 (3 * laneBias) 11
def bh11List : List Nat := (List.range 11).map fun b => bitHighPow2 11 b hMask11

/-- Full 12-bit (`4096`-lane) in-word Yates SOS in 12 GMP steps. -/
def sos12W (x : Nat) : Nat :=
  let x := x + ((x &&& lm12_0) <<< 64)
  let x := x + ((x &&& lm12_1) <<< 128)
  let x := x + ((x &&& lm12_2) <<< 256)
  let x := x + ((x &&& lm12_3) <<< 512)
  let x := x + ((x &&& lm12_4) <<< 1024)
  let x := x + ((x &&& lm12_5) <<< 2048)
  let x := x + ((x &&& lm12_6) <<< 4096)
  let x := x + ((x &&& lm12_7) <<< 8192)
  let x := x + ((x &&& lm12_8) <<< 16384)
  let x := x + ((x &&& lm12_9) <<< 32768)
  let x := x + ((x &&& lm12_10) <<< 65536)
  x + ((x &&& lm12_11) <<< 131072)

/-- High-bit mask for all lanes `i` containing `pat` (`pat &&& i == pat`), using precomputed `bms` and `hAll`. -/
def patHighAux : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | bm :: rest, p, acc => patHighAux rest (p >>> 1) (if (p &&& 1) == 1 then acc &&& bm else acc)

def patHighW (bms : List Nat) (hAll pat : Nat) : Nat := patHighAux bms pat hAll

/-- Check every lane of `w` (`2^k` lanes) is strictly `< 2^62` and `w < 2^(64 * 2^k)`. -/
def allLanesLt62N (totBits ttbMask w : Nat) : Bool :=
  decide (w < 1 <<< totBits) && ((w &&& ttbMask) == 0)


/-! ## Knuth Delta-Swap (12-bit / 4096-lane) & Overflow Masks -/
def totBits12 : Nat := 262144
def top4Mask12 : Nat := repLane2 ((1 <<< 64) - (1 <<< 60)) 12
def top16Mask12 : Nat := repLane2 ((1 <<< 64) - (1 <<< 48)) 12
def top20Mask12 : Nat := repLane2 ((1 <<< 64) - (1 <<< 44)) 12
def top32Mask12 : Nat := repLane2 ((1 <<< 64) - (1 <<< 32)) 12
def ttbMaskOf (k : Nat) : Nat := repLane2 (3 * laneBias) k
def lowMaskList (k : Nat) : List Nat := (List.range k).map fun b => lowMaskPow2 k b
def allLanesLtMask12 (mask w : Nat) : Bool := decide (w < 1 <<< totBits12) && ((w &&& mask) == 0)
def m10Pair12 (i j : Nat) : Nat := (lowMaskPow2 12 i <<< (64 <<< i)) &&& lowMaskPow2 12 j
def dPair12 (i j : Nat) : Nat := (64 <<< j) - (64 <<< i)
def dswapW (m10 d x : Nat) : Nat :=
  let t := ((x >>> d) ^^^ x) &&& m10
  x ^^^ t ^^^ (t <<< d)
def m10_0_1 : Nat := (lm12_0 <<< 64) &&& lm12_1
def m10_0_2 : Nat := (lm12_0 <<< 64) &&& lm12_2
def m10_0_3 : Nat := (lm12_0 <<< 64) &&& lm12_3
def m10_0_4 : Nat := (lm12_0 <<< 64) &&& lm12_4
def m10_0_5 : Nat := (lm12_0 <<< 64) &&& lm12_5
def m10_0_6 : Nat := (lm12_0 <<< 64) &&& lm12_6
def m10_0_7 : Nat := (lm12_0 <<< 64) &&& lm12_7
def m10_0_8 : Nat := (lm12_0 <<< 64) &&& lm12_8
def m10_0_9 : Nat := (lm12_0 <<< 64) &&& lm12_9
def m10_0_10 : Nat := (lm12_0 <<< 64) &&& lm12_10
def m10_0_11 : Nat := (lm12_0 <<< 64) &&& lm12_11
def m10_1_2 : Nat := (lm12_1 <<< 128) &&& lm12_2
def m10_1_3 : Nat := (lm12_1 <<< 128) &&& lm12_3
def m10_1_4 : Nat := (lm12_1 <<< 128) &&& lm12_4
def m10_1_5 : Nat := (lm12_1 <<< 128) &&& lm12_5
def m10_1_6 : Nat := (lm12_1 <<< 128) &&& lm12_6
def m10_1_7 : Nat := (lm12_1 <<< 128) &&& lm12_7
def m10_1_8 : Nat := (lm12_1 <<< 128) &&& lm12_8
def m10_1_9 : Nat := (lm12_1 <<< 128) &&& lm12_9
def m10_1_10 : Nat := (lm12_1 <<< 128) &&& lm12_10
def m10_1_11 : Nat := (lm12_1 <<< 128) &&& lm12_11
def m10_2_3 : Nat := (lm12_2 <<< 256) &&& lm12_3
def m10_2_4 : Nat := (lm12_2 <<< 256) &&& lm12_4
def m10_2_5 : Nat := (lm12_2 <<< 256) &&& lm12_5
def m10_2_6 : Nat := (lm12_2 <<< 256) &&& lm12_6
def m10_2_7 : Nat := (lm12_2 <<< 256) &&& lm12_7
def m10_2_8 : Nat := (lm12_2 <<< 256) &&& lm12_8
def m10_2_9 : Nat := (lm12_2 <<< 256) &&& lm12_9
def m10_2_10 : Nat := (lm12_2 <<< 256) &&& lm12_10
def m10_2_11 : Nat := (lm12_2 <<< 256) &&& lm12_11
def m10_3_4 : Nat := (lm12_3 <<< 512) &&& lm12_4
def m10_3_5 : Nat := (lm12_3 <<< 512) &&& lm12_5
def m10_3_6 : Nat := (lm12_3 <<< 512) &&& lm12_6
def m10_3_7 : Nat := (lm12_3 <<< 512) &&& lm12_7
def m10_3_8 : Nat := (lm12_3 <<< 512) &&& lm12_8
def m10_3_9 : Nat := (lm12_3 <<< 512) &&& lm12_9
def m10_3_10 : Nat := (lm12_3 <<< 512) &&& lm12_10
def m10_3_11 : Nat := (lm12_3 <<< 512) &&& lm12_11
def m10_4_5 : Nat := (lm12_4 <<< 1024) &&& lm12_5
def m10_4_6 : Nat := (lm12_4 <<< 1024) &&& lm12_6
def m10_4_7 : Nat := (lm12_4 <<< 1024) &&& lm12_7
def m10_4_8 : Nat := (lm12_4 <<< 1024) &&& lm12_8
def m10_4_9 : Nat := (lm12_4 <<< 1024) &&& lm12_9
def m10_4_10 : Nat := (lm12_4 <<< 1024) &&& lm12_10
def m10_4_11 : Nat := (lm12_4 <<< 1024) &&& lm12_11
def m10_5_6 : Nat := (lm12_5 <<< 2048) &&& lm12_6
def m10_5_7 : Nat := (lm12_5 <<< 2048) &&& lm12_7
def m10_5_8 : Nat := (lm12_5 <<< 2048) &&& lm12_8
def m10_5_9 : Nat := (lm12_5 <<< 2048) &&& lm12_9
def m10_5_10 : Nat := (lm12_5 <<< 2048) &&& lm12_10
def m10_5_11 : Nat := (lm12_5 <<< 2048) &&& lm12_11
def m10_6_7 : Nat := (lm12_6 <<< 4096) &&& lm12_7
def m10_6_8 : Nat := (lm12_6 <<< 4096) &&& lm12_8
def m10_6_9 : Nat := (lm12_6 <<< 4096) &&& lm12_9
def m10_6_10 : Nat := (lm12_6 <<< 4096) &&& lm12_10
def m10_6_11 : Nat := (lm12_6 <<< 4096) &&& lm12_11
def m10_7_8 : Nat := (lm12_7 <<< 8192) &&& lm12_8
def m10_7_9 : Nat := (lm12_7 <<< 8192) &&& lm12_9
def m10_7_10 : Nat := (lm12_7 <<< 8192) &&& lm12_10
def m10_7_11 : Nat := (lm12_7 <<< 8192) &&& lm12_11
def m10_8_9 : Nat := (lm12_8 <<< 16384) &&& lm12_9
def m10_8_10 : Nat := (lm12_8 <<< 16384) &&& lm12_10
def m10_8_11 : Nat := (lm12_8 <<< 16384) &&& lm12_11
def m10_9_10 : Nat := (lm12_9 <<< 32768) &&& lm12_10
def m10_9_11 : Nat := (lm12_9 <<< 32768) &&& lm12_11
def m10_10_11 : Nat := (lm12_10 <<< 65536) &&& lm12_11
def dswapPair12 (i j : Nat) : Nat × Nat :=
  match i with
  | 0 => match j with
    | 1 => (m10_0_1, 64)
    | 2 => (m10_0_2, 192)
    | 3 => (m10_0_3, 448)
    | 4 => (m10_0_4, 960)
    | 5 => (m10_0_5, 1984)
    | 6 => (m10_0_6, 4032)
    | 7 => (m10_0_7, 8128)
    | 8 => (m10_0_8, 16320)
    | 9 => (m10_0_9, 32704)
    | 10 => (m10_0_10, 65472)
    | 11 => (m10_0_11, 131008)
    | _ => (0, 0)
  | 1 => match j with
    | 2 => (m10_1_2, 128)
    | 3 => (m10_1_3, 384)
    | 4 => (m10_1_4, 896)
    | 5 => (m10_1_5, 1920)
    | 6 => (m10_1_6, 3968)
    | 7 => (m10_1_7, 8064)
    | 8 => (m10_1_8, 16256)
    | 9 => (m10_1_9, 32640)
    | 10 => (m10_1_10, 65408)
    | 11 => (m10_1_11, 130944)
    | _ => (0, 0)
  | 2 => match j with
    | 3 => (m10_2_3, 256)
    | 4 => (m10_2_4, 768)
    | 5 => (m10_2_5, 1792)
    | 6 => (m10_2_6, 3840)
    | 7 => (m10_2_7, 7936)
    | 8 => (m10_2_8, 16128)
    | 9 => (m10_2_9, 32512)
    | 10 => (m10_2_10, 65280)
    | 11 => (m10_2_11, 130816)
    | _ => (0, 0)
  | 3 => match j with
    | 4 => (m10_3_4, 512)
    | 5 => (m10_3_5, 1536)
    | 6 => (m10_3_6, 3584)
    | 7 => (m10_3_7, 7680)
    | 8 => (m10_3_8, 15872)
    | 9 => (m10_3_9, 32256)
    | 10 => (m10_3_10, 65024)
    | 11 => (m10_3_11, 130560)
    | _ => (0, 0)
  | 4 => match j with
    | 5 => (m10_4_5, 1024)
    | 6 => (m10_4_6, 3072)
    | 7 => (m10_4_7, 7168)
    | 8 => (m10_4_8, 15360)
    | 9 => (m10_4_9, 31744)
    | 10 => (m10_4_10, 64512)
    | 11 => (m10_4_11, 130048)
    | _ => (0, 0)
  | 5 => match j with
    | 6 => (m10_5_6, 2048)
    | 7 => (m10_5_7, 6144)
    | 8 => (m10_5_8, 14336)
    | 9 => (m10_5_9, 30720)
    | 10 => (m10_5_10, 63488)
    | 11 => (m10_5_11, 129024)
    | _ => (0, 0)
  | 6 => match j with
    | 7 => (m10_6_7, 4096)
    | 8 => (m10_6_8, 12288)
    | 9 => (m10_6_9, 28672)
    | 10 => (m10_6_10, 61440)
    | 11 => (m10_6_11, 126976)
    | _ => (0, 0)
  | 7 => match j with
    | 8 => (m10_7_8, 8192)
    | 9 => (m10_7_9, 24576)
    | 10 => (m10_7_10, 57344)
    | 11 => (m10_7_11, 122880)
    | _ => (0, 0)
  | 8 => match j with
    | 9 => (m10_8_9, 16384)
    | 10 => (m10_8_10, 49152)
    | 11 => (m10_8_11, 114688)
    | _ => (0, 0)
  | 9 => match j with
    | 10 => (m10_9_10, 32768)
    | 11 => (m10_9_11, 98304)
    | _ => (0, 0)
  | 10 => match j with
    | 11 => (m10_10_11, 65536)
    | _ => (0, 0)
  | _ => (0, 0)

end C100a
