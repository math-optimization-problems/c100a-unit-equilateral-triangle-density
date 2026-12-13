module

public import C100a.BesselCore
public import C100a.TransTrig
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open Finset MeasureTheory Filter Topology

noncomputable def besselJ0Int (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)

noncomputable def besselJ0Deriv (x : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin (x * Real.cos θ)

noncomputable def besselJ0Deriv2 (x : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.cos (x * Real.cos θ)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
      have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
        clear ih h1 hi
        induction s using Finset.induction_on with
        | empty => simp
        | insert j t hj iht =>
            have hfj := hf j (Finset.mem_insert_of_mem (Finset.mem_insert_self j t))
            have hft := iht (fun k hk => hf k (by
              rcases Finset.mem_insert.mp hk with rfl | hkt
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkt)))
            have heq : (fun x => ∑ k ∈ insert j t, f k x) = fun x => f j x + ∑ k ∈ t, f k x := by
              ext x; rw [Finset.sum_insert hj]
            rw [heq]; exact hfj.add hft
      have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
        ext x; rw [Finset.sum_insert hi]
      rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
          ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma integral_cos_pow_succ_recurrence (k : Nat) :
    ((2 * k + 2 : Nat) : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * k + 2)) =
    ((2 * k + 1 : Nat) : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * k)) := by
  let F : ℝ → ℝ := fun θ => Real.sin θ * (Real.cos θ) ^ (2 * k + 1)
  let f : ℝ → ℝ := fun θ =>
    ((2 * k + 2 : Nat) : ℝ) * (Real.cos θ) ^ (2 * k + 2) -
    ((2 * k + 1 : Nat) : ℝ) * (Real.cos θ) ^ (2 * k)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (f θ) θ := by
    intro θ _
    have h1 := Real.hasDerivAt_sin θ
    have h2 : HasDerivAt (fun t : ℝ => (Real.cos t) ^ (2 * k + 1))
        (((2 * k + 1 : Nat) : ℝ) * (Real.cos θ) ^ (2 * k) * (-Real.sin θ)) θ :=
      HasDerivAt.comp θ (hasDerivAt_pow (2 * k + 1) (Real.cos θ)) (Real.hasDerivAt_cos θ)
    have hmul := h1.mul h2
    have heq : Real.cos θ * (Real.cos θ) ^ (2 * k + 1) +
        Real.sin θ * (((2 * k + 1 : Nat) : ℝ) * (Real.cos θ) ^ (2 * k) * -Real.sin θ) = f θ := by
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
      dsimp only [f]
      push_cast
      have hp1 : Real.cos θ ^ (2 * k + 2) = Real.cos θ ^ (2 * k) * Real.cos θ ^ 2 := by ring
      have hp2 : Real.cos θ * Real.cos θ ^ (2 * k + 1) = Real.cos θ ^ (2 * k) * Real.cos θ ^ 2 := by ring
      have hp3 : Real.sin θ * (((2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k)) * -Real.sin θ) =
          -(2 * (k : ℝ) + 1) * Real.cos θ ^ (2 * k) * Real.sin θ ^ 2 := by ring
      rw [hp1, hp2, hp3, hsc]
      ring
    rwa [heq] at hmul
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by dsimp only [f]; fun_prop : Continuous f).intervalIntegrable 0 (2 * Real.pi))
  have hzero : F (2 * Real.pi) - F 0 = 0 := by simp [F, Real.sin_two_pi]
  rw [hzero] at hftc
  have hc1 : IntervalIntegrable (fun θ => ((2 * k + 2 : Nat) : ℝ) * (Real.cos θ) ^ (2 * k + 2))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ => ((2 * k + 1 : Nat) : ℝ) * (Real.cos θ) ^ (2 * k))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  change ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((2 * k + 2 : Nat) : ℝ) * (Real.cos θ) ^ (2 * k + 2) -
       ((2 * k + 1 : Nat) : ℝ) * (Real.cos θ) ^ (2 * k)) = 0 at hftc
  rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
  linarith

theorem integral_cos_pow_even : ∀ k : Nat,
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * k) =
      2 * Real.pi * (((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2)))
  | 0 => by simp
  | k + 1 => by
      have ih := integral_cos_pow_even k
      have hrec := integral_cos_pow_succ_recurrence k
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k2]
      have hne : ((2 * k + 2 : Nat) : ℝ) ≠ 0 := by positivity
      have hI : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * k + 2) =
          (((2 * k + 1 : Nat) : ℝ) / ((2 * k + 2 : Nat) : ℝ)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ (2 * k)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]; exact hrec
      rw [hI, ih]
      have hfac1 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
      have h4k : ((4 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      rw [hfac1, hfac2, pow_succ]
      push_cast
      field_simp [hne, hkf, hk1, h4k]
      ring

theorem risingEven_four : ∀ k : Nat, risingEven 4 k = 2 ^ k * (k + 1).factorial
  | 0 => by simp [risingEven]
  | k + 1 => by
      simp only [risingEven, risingEven_four k, Nat.pow_succ, Nat.factorial_succ]
      ring

private lemma cos_abs_sub_cosSum_le (N : Nat) (y : ℝ) :
    |Real.cos y - cosSum (2 * N + 1) y| ≤ |y| ^ (2 * (2 * N + 1)) / ((2 * (2 * N + 1)).factorial : ℝ) := by
  have hev_c : Real.cos |y| = Real.cos y := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hev_s : ∀ m : Nat, cosSum m |y| = cosSum m y := fun m => by
    unfold cosSum
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : |y| ^ (2 * j) = y ^ (2 * j) := by rw [pow_mul, sq_abs, ← pow_mul]
    rw [hp]
  rw [← hev_c, ← hev_s]
  have hb := trig_alternating_bounds N |y| (abs_nonneg y)
  have hdiff : cosSum (2 * N + 2) |y| =
      cosSum (2 * N + 1) |y| - |y| ^ (2 * (2 * N + 1)) / ((2 * (2 * N + 1)).factorial : ℝ) := by
    unfold cosSum
    have h2 : 2 * N + 2 = (2 * N + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ]
    have hneg : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hneg]; ring
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2.2.1, hdiff]

private lemma sin_abs_sub_sinSum_le (N : Nat) (y : ℝ) :
    |Real.sin y - sinSum (2 * N + 1) y| ≤ |y| ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ) := by
  have hodd_s : ∀ m : Nat, sinSum m (-y) = -sinSum m y := fun m => by
    unfold sinSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : (-y) ^ (2 * j + 1) = -(y ^ (2 * j + 1)) := Odd.neg_pow ⟨j, rfl⟩ y
    rw [hp]; ring
  have hpos : ∀ t : ℝ, 0 ≤ t →
      |Real.sin t - sinSum (2 * N + 1) t| ≤ t ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ) := by
    intro t ht
    have hb := trig_alternating_bounds N t ht
    have hdiff : sinSum (2 * N + 2) t =
        sinSum (2 * N + 1) t - t ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ) := by
      unfold sinSum
      have h2 : 2 * N + 2 = (2 * N + 1) + 1 := by omega
      rw [h2, Finset.sum_range_succ]
      have hneg : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hneg]; ring
    rw [abs_le]
    constructor <;> linarith [hb.2.1, hb.2.2.2, hdiff]
  rcases le_total 0 y with hy | hy
  · simpa [abs_of_nonneg hy] using hpos y hy
  · have h := hpos (-y) (by linarith)
    rw [Real.sin_neg, hodd_s] at h
    rw [abs_of_nonpos hy]
    have hrew : |-Real.sin y - -sinSum (2 * N + 1) y| = |Real.sin y - sinSum (2 * N + 1) y| := by
      have : -Real.sin y - -sinSum (2 * N + 1) y = -(Real.sin y - sinSum (2 * N + 1) y) := by ring
      rw [this, abs_neg]
    rwa [hrew] at h

private lemma tendsto_pow_div_factorial_zero {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : Nat => c ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * c)
  have hgeom : ∀ j : Nat, c ^ (N + j) / (((N + j).factorial : Nat) : ℝ) ≤
      (c ^ N / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hidx : N + (j + 1) = (N + j) + 1 := by omega
        rw [hidx, pow_succ, Nat.factorial_succ]
        have hpos1 : (0 : ℝ) < ((N + j + 1 : Nat) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((N + j).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hrat : c / ((N + j + 1 : Nat) : ℝ) ≤ (1 : ℝ) / 2 := by
          rw [div_le_iff₀ hpos1]
          have hleN : (N : ℝ) ≤ ((N + j + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : N ≤ N + j + 1)
          linarith
        calc c ^ (N + j) * c / (((N + j + 1) * (N + j).factorial : Nat) : ℝ)
            = (c ^ (N + j) / ((N + j).factorial : ℝ)) * (c / ((N + j + 1 : Nat) : ℝ)) := by
                push_cast; field_simp [hpos1.ne', hpos2.ne']
          _ ≤ (c ^ (N + j) / ((N + j).factorial : ℝ)) * ((1 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
          _ ≤ ((c ^ N / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ j) * ((1 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right ih (by norm_num)
          _ = (c ^ N / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ (j + 1) := by rw [pow_succ]; ring
  have ht : Tendsto (fun j : Nat => (c ^ N / (N.factorial : ℝ)) * ((1 : ℝ) / 2) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)).const_mul
      (c ^ N / (N.factorial : ℝ))
  have hshift : Tendsto (fun j : Nat => c ^ (j + N) / (((j + N).factorial : Nat) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun j => by positivity) (fun j => by rw [Nat.add_comm]; exact hgeom j) ht
  exact (tendsto_add_atTop_iff_nat N).mp hshift

theorem besselJ0Int_eq_besselJ0 (x : ℝ) : besselJ0Int x = besselJ0 x := by
  have hps : Tendsto (fun N : Nat => ∑ k ∈ range (2 * N + 1), (-1 : ℝ) ^ k * omegaTermMag 2 k x)
      atTop (𝓝 (besselJ0 x)) := by
    rw [besselJ0_eq_sphericalBessel_two]
    have h1 := (summable_omegaSigned (d := 2) (by decide) x).hasSum.tendsto_sum_nat
    exact h1.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
  have hint_eq : ∀ M : Nat,
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), cosSum M (x * Real.cos θ) =
      ∑ k ∈ range M, (-1 : ℝ) ^ k * omegaTermMag 2 k x := by
    intro M
    unfold cosSum
    rw [intervalIntegral_finset_sum _ _ _ _ (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrew : (fun θ => (-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k) / ((2 * k).factorial : ℝ)) =
        fun θ => ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) * (Real.cos θ) ^ (2 * k) := by
      ext θ; rw [mul_pow]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_pow_even k]
    unfold omegaTermMag
    rw [risingEven_two k]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hf2 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2k : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hxpow : (x ^ 2 / 2) ^ k = x ^ (2 * k) / (2 : ℝ) ^ k := by rw [div_pow, pow_mul]
    rw [h4, hxpow]; push_cast; field_simp [hpi, hf2, hfk, h2k]
  have hconv : Tendsto (fun N : Nat => ∑ k ∈ range (2 * N + 1), (-1 : ℝ) ^ k * omegaTermMag 2 k x)
      atTop (𝓝 (besselJ0Int x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun N : Nat => |x| ^ (2 * (2 * N + 1)) / ((2 * (2 * N + 1)).factorial : ℝ))
        atTop (𝓝 0) :=
      (tendsto_pow_div_factorial_zero (abs_nonneg x)).comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp ht0) ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [Real.dist_eq, abs_sub_comm, ← hint_eq (2 * N + 1)]
    unfold besselJ0Int
    have hcont_cs : Continuous (fun θ : ℝ => cosSum (2 * N + 1) (x * Real.cos θ)) :=
      (by unfold cosSum; fun_prop : Continuous (cosSum (2 * N + 1))).comp (by fun_prop)
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (hcont_cs.intervalIntegrable _ _)]
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hle : |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos (x * Real.cos θ) - cosSum (2 * N + 1) (x * Real.cos θ))| ≤
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), |x| ^ (2 * (2 * N + 1)) / ((2 * (2 * N + 1)).factorial : ℝ) := by
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs h2pi) ?_
      refine intervalIntegral.integral_mono_on h2pi
        ((Continuous.abs ((by fun_prop : Continuous _).sub hcont_cs)).intervalIntegrable _ _)
        intervalIntegrable_const fun θ _ => ?_
      refine le_trans (cos_abs_sub_cosSum_le N (x * Real.cos θ)) ?_
      have hc : |x * Real.cos θ| ≤ |x| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one θ)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc _) (by positivity)
    have hconst : ∫ _θ in (0 : ℝ)..(2 * Real.pi), |x| ^ (2 * (2 * N + 1)) / ((2 * (2 * N + 1)).factorial : ℝ) =
        (2 * Real.pi) * (|x| ^ (2 * (2 * N + 1)) / ((2 * (2 * N + 1)).factorial : ℝ)) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst] at hle
    have hlt := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hcancel : (1 / (2 * Real.pi)) * ((2 * Real.pi) * (|x| ^ (2 * (2 * N + 1)) / ((2 * (2 * N + 1)).factorial : ℝ))) =
        |x| ^ (2 * (2 * N + 1)) / ((2 * (2 * N + 1)).factorial : ℝ) := by
      field_simp [Real.pi_ne_zero]
    nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)), hcancel]
  exact tendsto_nhds_unique hconv hps

theorem besselJ0Deriv_eq_sphericalBessel_four (x : ℝ) :
    besselJ0Deriv x = -(x / 2) * sphericalBessel 4 x := by
  have hps : Tendsto (fun N : Nat => -(x / 2) * ∑ k ∈ range (2 * N + 1), (-1 : ℝ) ^ k * omegaTermMag 4 k x)
      atTop (𝓝 (-(x / 2) * sphericalBessel 4 x)) := by
    have h1 := (summable_omegaSigned (d := 4) (by decide) x).hasSum.tendsto_sum_nat
    exact (h1.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))).const_mul _
  have hint_eq : ∀ M : Nat,
      -(1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * sinSum M (x * Real.cos θ) =
      -(x / 2) * ∑ k ∈ range M, (-1 : ℝ) ^ k * omegaTermMag 4 k x := by
    intro M
    unfold sinSum
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral_finset_sum _ _ _ _ (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrew : (fun θ => Real.cos θ * ((-1 : ℝ) ^ k * (x * Real.cos θ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) =
        fun θ => ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * (Real.cos θ) ^ (2 * (k + 1)) := by
      ext θ; rw [mul_pow]; have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_pow_even (k + 1)]
    unfold omegaTermMag
    rw [risingEven_four k]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hf1 : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2k : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have hfac2 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1).factorial := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hfac_k1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have h4 : (4 : ℝ) ^ (k + 1) = 4 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
      rw [pow_succ, ← mul_pow]; norm_num; ring
    have hxpow : (x ^ 2 / 2) ^ k = x ^ (2 * k) / (2 : ℝ) ^ k := by rw [div_pow, pow_mul]
    rw [hfac2, h4, hxpow, pow_succ x (2 * k)]; push_cast
    have hk1ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [hfac_k1]; push_cast
    field_simp [hpi, hf1, hfk, hk1ne, h2k]
    ring
  have hconv : Tendsto (fun N : Nat => -(x / 2) * ∑ k ∈ range (2 * N + 1), (-1 : ℝ) ^ k * omegaTermMag 4 k x)
      atTop (𝓝 (besselJ0Deriv x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun N : Nat => |x| ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ))
        atTop (𝓝 0) :=
      (tendsto_pow_div_factorial_zero (abs_nonneg x)).comp
        (Filter.tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp ht0) ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [Real.dist_eq, abs_sub_comm, ← hint_eq (2 * N + 1)]
    unfold besselJ0Deriv
    have hcont_ss : Continuous (fun θ : ℝ => Real.cos θ * sinSum (2 * N + 1) (x * Real.cos θ)) :=
      (by fun_prop : Continuous Real.cos).mul
        ((by unfold sinSum; fun_prop : Continuous (sinSum (2 * N + 1))).comp (by fun_prop))
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (hcont_ss.intervalIntegrable _ _)]
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hle : |∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos θ * Real.sin (x * Real.cos θ) - Real.cos θ * sinSum (2 * N + 1) (x * Real.cos θ))| ≤
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), |x| ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ) := by
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs h2pi) ?_
      refine intervalIntegral.integral_mono_on h2pi
        ((Continuous.abs ((by fun_prop : Continuous _).sub hcont_ss)).intervalIntegrable _ _)
        intervalIntegrable_const fun θ _ => ?_
      rw [← mul_sub, abs_mul]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)) ?_
      refine le_trans (sin_abs_sub_sinSum_le N (x * Real.cos θ)) ?_
      have hc : |x * Real.cos θ| ≤ |x| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one θ)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc _) (by positivity)
    have hconst : ∫ _θ in (0 : ℝ)..(2 * Real.pi), |x| ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ) =
        (2 * Real.pi) * (|x| ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ)) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst] at hle
    have hlt := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hcancel : (1 / (2 * Real.pi)) * ((2 * Real.pi) * (|x| ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ))) =
        |x| ^ (2 * (2 * N + 1) + 1) / ((2 * (2 * N + 1) + 1).factorial : ℝ) := by
      field_simp [Real.pi_ne_zero]
    nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)), hcancel]
  exact tendsto_nhds_unique hconv hps


end C100a
