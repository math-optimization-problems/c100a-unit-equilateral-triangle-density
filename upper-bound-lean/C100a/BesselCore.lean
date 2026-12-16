module

public import C100a.FixedIv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import C100a.BochnerData


@[expose] public section

namespace C100a

open Finset

def risingEven (d : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => risingEven d k * (d + 2 * k)

noncomputable def sphericalBessel (d : Nat) (x : ℝ) : ℝ :=
  ∑' k : Nat, (-1 : ℝ) ^ k * ((x ^ 2 / 2) ^ k / ((k.factorial : ℝ) * (risingEven d k : ℝ)))

noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : Nat, (-1 : ℝ) ^ k * ((x ^ 2 / 4) ^ k / ((k.factorial : ℝ) ^ 2))

theorem risingEven_pos {d : Nat} (hd : 0 < d) : ∀ k : Nat, 0 < risingEven d k
  | 0 => by simp [risingEven]
  | k + 1 => Nat.mul_pos (risingEven_pos hd k) (by omega)

theorem risingEven_two : ∀ k : Nat, risingEven 2 k = 2 ^ k * k.factorial
  | 0 => by simp [risingEven]
  | k + 1 => by
      simp only [risingEven, risingEven_two k, Nat.pow_succ, Nat.factorial_succ]
      ring

noncomputable def omegaTermMag (d k : Nat) (x : ℝ) : ℝ :=
  (x ^ 2 / 2) ^ k / ((k.factorial : ℝ) * (risingEven d k : ℝ))

theorem besselJ0_eq_sphericalBessel_two (x : ℝ) : besselJ0 x = sphericalBessel 2 x := by
  unfold besselJ0 sphericalBessel
  congr 1; funext k
  congr 1
  rw [risingEven_two k]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  push_cast
  have hpow : (x ^ 2 / 4) ^ k = (x ^ 2 / 2) ^ k / (2 : ℝ) ^ k := by
    rw [← div_pow]; congr 1; ring
  rw [hpow]
  field_simp [hf, h2]

theorem omegaTermMag_nonneg {d : Nat} (hd : 0 < d) (k : Nat) (x : ℝ) :
    0 ≤ omegaTermMag d k x := by
  unfold omegaTermMag
  have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hr : (0 : ℝ) < (risingEven d k : ℝ) := Nat.cast_pos.mpr (risingEven_pos hd k)
  positivity

theorem omegaTermMag_succ {d : Nat} (hd : 0 < d) (k : Nat) (x : ℝ) :
    omegaTermMag d (k + 1) x =
      omegaTermMag d k x * (x ^ 2 / 2) / (((k + 1) * (d + 2 * k) : Nat) : ℝ) := by
  unfold omegaTermMag
  simp only [pow_succ, Nat.factorial_succ, risingEven]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hr : (risingEven d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (risingEven_pos hd k).ne'
  have hk1 : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
  have hd2 : ((d + 2 * k : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hf, hr, hk1, hd2]

theorem omegaTermMag_le_tail_geom {d N : Nat} (hd : 0 < d) {x : ℝ}
    (hstep : x ^ 2 / 2 ≤ (((N + 1) * (d + 2 * N) : Nat) : ℝ) / 2) :
    ∀ j : Nat, omegaTermMag d (N + j) x ≤ omegaTermMag d N x * ((1 : ℝ) / 2) ^ j
  | 0 => by simp
  | j + 1 => by
      have ih := omegaTermMag_le_tail_geom hd hstep j
      have hidx : N + (j + 1) = (N + j) + 1 := by omega
      rw [hidx, omegaTermMag_succ hd (N + j) x]
      have hden_pos : (0 : ℝ) < (((N + j + 1) * (d + 2 * (N + j)) : Nat) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have hden_ge : (((N + 1) * (d + 2 * N) : Nat) : ℝ) ≤
          (((N + j + 1) * (d + 2 * (N + j)) : Nat) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (by omega) (by omega)
      have hratio : (x ^ 2 / 2) / (((N + j + 1) * (d + 2 * (N + j)) : Nat) : ℝ) ≤ (1 : ℝ) / 2 := by
        rw [div_le_iff₀ hden_pos]
        linarith
      have hmag_nn : 0 ≤ omegaTermMag d (N + j) x := omegaTermMag_nonneg hd (N + j) x
      calc omegaTermMag d (N + j) x * (x ^ 2 / 2) / (((N + j + 1) * (d + 2 * (N + j)) : Nat) : ℝ)
          = omegaTermMag d (N + j) x * ((x ^ 2 / 2) / (((N + j + 1) * (d + 2 * (N + j)) : Nat) : ℝ)) := by ring
        _ ≤ omegaTermMag d (N + j) x * ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hratio hmag_nn
        _ ≤ (omegaTermMag d N x * ((1 : ℝ) / 2) ^ j) * ((1 : ℝ) / 2) := by
            exact mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = omegaTermMag d N x * ((1 : ℝ) / 2) ^ (j + 1) := by rw [pow_succ]; ring

theorem summable_omegaTermMag {d : Nat} (hd : 0 < d) (x : ℝ) :
    Summable (fun k : Nat => omegaTermMag d k x) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (x ^ 2)
  have hstep : x ^ 2 / 2 ≤ (((N + 1) * (d + 2 * N) : Nat) : ℝ) / 2 := by
    have hge : N ≤ (N + 1) * (d + 2 * N) := by
      have : 1 ≤ d + 2 * N := by omega
      nlinarith
    have hgeR : (N : ℝ) ≤ (((N + 1) * (d + 2 * N) : Nat) : ℝ) := by exact_mod_cast hge
    linarith
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun j : Nat => omegaTermMag d N x * ((1 : ℝ) / 2) ^ j) :=
    (summable_geometric_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_nonneg_of_le
    (fun j => omegaTermMag_nonneg hd (j + N) x)
    (fun j => by rw [Nat.add_comm]; exact omegaTermMag_le_tail_geom hd hstep j)
    hgeom

theorem summable_omegaSigned {d : Nat} (hd : 0 < d) (x : ℝ) :
    Summable (fun k : Nat => (-1 : ℝ) ^ k * omegaTermMag d k x) := by
  refine Summable.of_norm ?_
  have heq : (fun k : Nat => ‖(-1 : ℝ) ^ k * omegaTermMag d k x‖) =
      (fun k : Nat => omegaTermMag d k x) := by
    funext k
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (omegaTermMag_nonneg hd k x)]
  rw [heq]
  exact summable_omegaTermMag hd x

theorem sphericalBessel_zero (d : Nat) : sphericalBessel d 0 = 1 := by
  unfold sphericalBessel
  rw [tsum_eq_single 0]
  · simp [risingEven]
  · intro k hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]

theorem besselJ0_zero : besselJ0 0 = 1 := by
  rw [besselJ0_eq_sphericalBessel_two]
  exact sphericalBessel_zero 2

theorem sphericalBessel_neg (d : Nat) (x : ℝ) : sphericalBessel d (-x) = sphericalBessel d x := by
  unfold sphericalBessel
  simp

theorem besselJ0_neg (x : ℝ) : besselJ0 (-x) = besselJ0 x := by
  simp [besselJ0_eq_sphericalBessel_two, sphericalBessel_neg]

theorem sphericalBessel_tail_bound {d N : Nat} (hd : 0 < d) {x : ℝ}
    (hstep : x ^ 2 / 2 ≤ (((N + 1) * (d + 2 * N) : Nat) : ℝ) / 2) :
    |sphericalBessel d x - ∑ k ∈ range N, (-1 : ℝ) ^ k * omegaTermMag d k x| ≤
      2 * omegaTermMag d N x := by
  have hs := summable_omegaSigned hd x
  have hsplit := hs.sum_add_tsum_nat_add N
  have hdiff : sphericalBessel d x - ∑ k ∈ range N, (-1 : ℝ) ^ k * omegaTermMag d k x =
      ∑' j : Nat, (-1 : ℝ) ^ (j + N) * omegaTermMag d (j + N) x := by
    have hsp : sphericalBessel d x = ∑' k : Nat, (-1 : ℝ) ^ k * omegaTermMag d k x := rfl
    rw [hsp]; linarith
  rw [hdiff]
  have hs_shift : Summable (fun j : Nat => (-1 : ℝ) ^ (j + N) * omegaTermMag d (j + N) x) :=
    (summable_nat_add_iff N).mpr hs
  have hs_norm : Summable (fun j : Nat => omegaTermMag d (N + j) x) := by
    have := (summable_nat_add_iff N).mpr (summable_omegaTermMag hd x)
    simpa [Nat.add_comm] using this
  have hnorm_le : |∑' j : Nat, (-1 : ℝ) ^ (j + N) * omegaTermMag d (j + N) x| ≤
      ∑' j : Nat, omegaTermMag d (N + j) x := by
    have heq : (fun j : Nat => ‖(-1 : ℝ) ^ (j + N) * omegaTermMag d (j + N) x‖) =
        (fun j : Nat => omegaTermMag d (N + j) x) := by
      funext j
      rw [Nat.add_comm j N, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Real.norm_of_nonneg (omegaTermMag_nonneg hd (N + j) x)]
    have hs_sn : Summable (fun j : Nat => ‖(-1 : ℝ) ^ (j + N) * omegaTermMag d (j + N) x‖) := by
      rw [heq]; exact hs_norm
    have h1 := norm_tsum_le_tsum_norm hs_sn
    rw [heq] at h1
    simpa [Real.norm_eq_abs] using h1
  have hgeom : Summable (fun j : Nat => omegaTermMag d N x * ((1 : ℝ) / 2) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_le : (∑' j : Nat, omegaTermMag d (N + j) x) ≤
      ∑' j : Nat, omegaTermMag d N x * ((1 : ℝ) / 2) ^ j :=
    hs_norm.tsum_le_tsum (omegaTermMag_le_tail_geom hd hstep) hgeom
  have hgeom_val : (∑' j : Nat, omegaTermMag d N x * ((1 : ℝ) / 2) ^ j) =
      2 * omegaTermMag d N x := by
    rw [tsum_mul_left, tsum_geometric_two]; ring
  linarith


def omegaSeriesLoop (base d : Nat) (uIv : FixedIv) :
    Nat → Nat → Bool → FixedIv → FixedIv → FixedIv × FixedIv
  | 0, _, _, term, acc => (term, acc)
  | rem + 1, k, neg, term, acc =>
      let acc' := if neg then acc.sub term else acc.add term
      let term' := (term.mul base uIv).divNat ((k + 1) * (d + 2 * k))
      omegaSeriesLoop base d uIv rem (k + 1) (!neg) term' acc'

def sphericalBesselIv (base d N : Nat) (xIv : FixedIv) : FixedIv :=
  let uIv := (xIv.sqr base).divNat 2
  let res := omegaSeriesLoop base d uIv N 0 false (FixedIv.ofInt base 1) (FixedIv.ofInt base 0)
  res.2.widen (2 * res.1.hi)

def sphericalBesselTailOk (base d N : Nat) (xIv : FixedIv) : Bool :=
  let uIv := (xIv.sqr base).divNat 2
  decide (0 < base ∧ 0 < d ∧ 2 * uIv.hi ≤ (((N + 1) * (d + 2 * N) : Nat) : Int) * (base : Int))

private theorem omegaSeriesLoop_sound {base d : Nat} (hb : 0 < base) (hd : 0 < d)
    {uIv : FixedIv} {x : ℝ} (hu : uIv.contains base (x ^ 2 / 2)) :
    ∀ (steps k : Nat) (neg : Bool) (term acc : FixedIv),
      neg = decide (k % 2 = 1) →
      term.contains base (omegaTermMag d k x) →
      acc.contains base (∑ i ∈ range k, (-1 : ℝ) ^ i * omegaTermMag d i x) →
      let r := omegaSeriesLoop base d uIv steps k neg term acc
      r.1.contains base (omegaTermMag d (k + steps) x) ∧
      r.2.contains base (∑ i ∈ range (k + steps), (-1 : ℝ) ^ i * omegaTermMag d i x)
  | 0, k, neg, term, acc, _, ht, ha => by simpa [omegaSeriesLoop] using ⟨ht, ha⟩
  | steps + 1, k, neg, term, acc, hneg, ht, ha => by
      have hsign : (if neg then -omegaTermMag d k x else omegaTermMag d k x) =
          (-1 : ℝ) ^ k * omegaTermMag d k x := by
        subst hneg
        by_cases hodd : k % 2 = 1
        · have hk : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
          simp [hodd, hk]
        · have hev : k % 2 = 0 := by omega
          have hk : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
          simp [hodd, hk]
      have ha' : (if neg then acc.sub term else acc.add term).contains base
          (∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * omegaTermMag d i x) := by
        rw [Finset.sum_range_succ, ← hsign]
        cases neg
        · simpa using FixedIv.add_sound ha ht
        · have hsub := FixedIv.sub_sound ha ht
          simpa [sub_eq_add_neg] using hsub
      have ht' : ((term.mul base uIv).divNat ((k + 1) * (d + 2 * k))).contains base
          (omegaTermMag d (k + 1) x) := by
        rw [omegaTermMag_succ hd k x]
        exact FixedIv.divNat_sound hb (Nat.mul_pos (by omega) (by omega)) (FixedIv.mul_sound hb ht hu)
      have hneg' : (!neg) = decide ((k + 1) % 2 = 1) := by
        subst hneg
        by_cases hodd : k % 2 = 1
        · have hne : (k + 1) % 2 ≠ 1 := by omega
          simp [hodd, hne]
        · have h1 : (k + 1) % 2 = 1 := by omega
          simp [hodd, h1]
      have hrec := omegaSeriesLoop_sound hb hd hu steps (k + 1) (!neg)
        ((term.mul base uIv).divNat ((k + 1) * (d + 2 * k)))
        (if neg then acc.sub term else acc.add term) hneg' ht' ha'
      have hk : k + 1 + steps = k + (steps + 1) := by omega
      simpa [omegaSeriesLoop, hk] using hrec

theorem sphericalBesselIv_sound {base d N : Nat} {xIv : FixedIv} {x : ℝ}
    (hok : sphericalBesselTailOk base d N xIv = true)
    (hx : xIv.contains base x) :
    (sphericalBesselIv base d N xIv).contains base (sphericalBessel d x) := by
  unfold sphericalBesselTailOk at hok
  simp only [decide_eq_true_eq] at hok
  rcases hok with ⟨hb, hd, htail_int⟩
  have hu : ((xIv.sqr base).divNat 2).contains base (x ^ 2 / 2) := by
    have hsq := FixedIv.sqr_sound hb hx
    have hdiv := FixedIv.divNat_sound hb (by omega : 0 < 2) hsq
    simpa [sq] using hdiv
  have ht0 : (FixedIv.ofInt base 1).contains base (omegaTermMag d 0 x) := by
    simpa [omegaTermMag, risingEven] using FixedIv.ofInt_sound hb 1
  have ha0 : (FixedIv.ofInt base 0).contains base (∑ i ∈ range 0, (-1 : ℝ) ^ i * omegaTermMag d i x) := by
    simpa using FixedIv.ofInt_sound hb 0
  have hloop := omegaSeriesLoop_sound hb hd hu N 0 false (FixedIv.ofInt base 1) (FixedIv.ofInt base 0)
    (by decide) ht0 ha0
  simp only [Nat.zero_add] at hloop
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hstep : x ^ 2 / 2 ≤ (((N + 1) * (d + 2 * N) : Nat) : ℝ) / 2 := by
    have h1 : x ^ 2 / 2 ≤ fixedVal base ((xIv.sqr base).divNat 2).hi := hu.2
    have h2 : fixedVal base ((xIv.sqr base).divNat 2).hi ≤
        (((N + 1) * (d + 2 * N) : Nat) : ℝ) / 2 := by
      unfold fixedVal
      rw [div_le_div_iff₀ hbr (by norm_num)]
      have hc : ((2 * ((xIv.sqr base).divNat 2).hi : Int) : ℝ) ≤
          ((((N + 1) * (d + 2 * N) : Nat) : Int) * (base : Int) : ℝ) := by exact_mod_cast htail_int
      push_cast at hc ⊢; linarith
    exact le_trans h1 h2
  have htb := sphericalBessel_tail_bound hd hstep
  have herr : |sphericalBessel d x - ∑ k ∈ range N, (-1 : ℝ) ^ k * omegaTermMag d k x| ≤
      fixedVal base (2 * (omegaSeriesLoop base d ((xIv.sqr base).divNat 2) N 0 false
        (FixedIv.ofInt base 1) (FixedIv.ofInt base 0)).1.hi) := by
    have hmag_le := hloop.1.2
    unfold fixedVal at hmag_le ⊢
    push_cast
    rw [mul_div_assoc]
    linarith
  have hw := FixedIv.widen_sound hloop.2 herr
  have hrew : (∑ k ∈ range N, (-1 : ℝ) ^ k * omegaTermMag d k x) +
      (sphericalBessel d x - ∑ k ∈ range N, (-1 : ℝ) ^ k * omegaTermMag d k x) =
      sphericalBessel d x := by ring
  simpa [sphericalBesselIv, hrew] using hw

theorem besselJ0Iv_sound {base N : Nat} {xIv : FixedIv} {x : ℝ}
    (hok : sphericalBesselTailOk base 2 N xIv = true)
    (hx : xIv.contains base x) :
    (sphericalBesselIv base 2 N xIv).contains base (besselJ0 x) := by
  rw [besselJ0_eq_sphericalBessel_two]
  exact sphericalBesselIv_sound hok hx

end C100a
