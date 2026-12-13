module

public import C100a.BesselIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace C100a

open Finset MeasureTheory Filter Topology

private lemma mul_le_one_of_le_one' {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha1 hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

theorem hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt besselJ0 (besselJ0Deriv x) x := by
  have heq : besselJ0 = besselJ0Int := (funext besselJ0Int_eq_besselJ0).symm
  rw [heq]
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun t θ => Real.cos (t * Real.cos θ))
    (F' := fun t θ => -Real.cos θ * Real.sin (t * Real.cos θ))
    (x₀ := x) (a := (0 : ℝ)) (b := 2 * Real.pi) (bound := fun _ => (1 : ℝ)) (s := Set.univ)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_one_of_le_one' (Real.abs_cos_le_one θ) (abs_nonneg _) (Real.abs_sin_le_one _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ t _ => by
      have h1 : HasDerivAt (fun s => s * Real.cos θ) (Real.cos θ) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.cos θ)
      have h2 := h1.cos
      convert h2 using 1; ring)
  have hmul := hmain.2.const_mul (1 / (2 * Real.pi))
  have hfun : besselJ0Int = fun y => 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (y * Real.cos θ) := rfl
  rw [hfun]
  convert hmul using 1
  unfold besselJ0Deriv
  have hneg : (fun θ => -Real.cos θ * Real.sin (x * Real.cos θ)) =
      fun θ => -(Real.cos θ * Real.sin (x * Real.cos θ)) := by ext θ; ring
  rw [hneg, intervalIntegral.integral_neg]; ring

theorem hasDerivAt_besselJ0Deriv (x : ℝ) : HasDerivAt besselJ0Deriv (besselJ0Deriv2 x) x := by
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun t θ => Real.cos θ * Real.sin (t * Real.cos θ))
    (F' := fun t θ => (Real.cos θ) ^ 2 * Real.cos (t * Real.cos θ))
    (x₀ := x) (a := (0 : ℝ)) (b := 2 * Real.pi) (bound := fun _ => (1 : ℝ)) (s := Set.univ)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have h1 : |Real.cos θ| ^ 2 ≤ 1 := by nlinarith [Real.abs_cos_le_one θ, abs_nonneg (Real.cos θ)]
      exact mul_le_one_of_le_one' h1 (abs_nonneg _) (Real.abs_cos_le_one _))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ t _ => by
      have h1 : HasDerivAt (fun s => s * Real.cos θ) (Real.cos θ) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.cos θ)
      have h2 := h1.sin.const_mul (Real.cos θ)
      convert h2 using 1; ring)
  exact hmain.2.const_mul (-(1 / (2 * Real.pi)))

theorem abs_besselJ0Deriv_le_one (x : ℝ) : |besselJ0Deriv x| ≤ 1 := by
  unfold besselJ0Deriv
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hle : |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin (x * Real.cos θ)| ≤
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs h2pi) ?_
    refine intervalIntegral.integral_mono_on h2pi
      ((Continuous.abs (by fun_prop)).intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ => by
        rw [abs_mul]
        exact mul_le_one_of_le_one' (Real.abs_cos_le_one θ) (abs_nonneg _) (Real.abs_sin_le_one _)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin (x * Real.cos θ)|
      ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [Real.pi_ne_zero]

theorem abs_besselJ0Deriv2_le_half (x : ℝ) : |besselJ0Deriv2 x| ≤ (1 : ℝ) / 2 := by
  unfold besselJ0Deriv2
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hle : |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.cos (x * Real.cos θ)| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 := by
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs h2pi) ?_
    refine intervalIntegral.integral_mono_on h2pi
      ((Continuous.abs (by fun_prop)).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ _ => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hcos2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 = Real.pi := by
    have h1 := integral_cos_pow_even 1
    have h2 : (2 * 1).factorial = 2 := rfl
    have h3 : (1 : Nat).factorial = 1 := rfl
    rw [h2, h3] at h1
    linarith [h1]
  rw [hcos2] at hle
  calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.cos (x * Real.cos θ)|
      ≤ (1 / (2 * Real.pi)) * Real.pi := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 / 2 := by field_simp [Real.pi_ne_zero]

theorem besselJ0_ode (x : ℝ) :
    x * besselJ0Deriv2 x + besselJ0Deriv x + x * besselJ0 x = 0 := by
  rw [← besselJ0Int_eq_besselJ0 x]
  unfold besselJ0Deriv2 besselJ0Deriv besselJ0Int
  let F : ℝ → ℝ := fun θ => -Real.sin θ * Real.sin (x * Real.cos θ)
  let f : ℝ → ℝ := fun θ =>
    x * (1 - (Real.cos θ) ^ 2) * Real.cos (x * Real.cos θ) - Real.cos θ * Real.sin (x * Real.cos θ)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (f θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => -Real.sin t) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (x * Real.cos t))
        (Real.cos (x * Real.cos θ) * (x * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul x).sin
    have hmul := h1.mul h2
    have heq : -Real.cos θ * Real.sin (x * Real.cos θ) +
        -Real.sin θ * (Real.cos (x * Real.cos θ) * (x * -Real.sin θ)) = f θ := by
      dsimp only [f]
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
      have h1' : -Real.sin θ * (Real.cos (x * Real.cos θ) * (x * -Real.sin θ)) =
          x * Real.sin θ ^ 2 * Real.cos (x * Real.cos θ) := by ring
      rw [h1', hsc]; ring
    convert hmul using 1
    exact heq.symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by dsimp only [f]; fun_prop : Continuous f).intervalIntegrable 0 (2 * Real.pi))
  have hzero : F (2 * Real.pi) - F 0 = 0 := by simp [F, Real.sin_two_pi]
  rw [hzero] at hftc
  have hlin : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      x * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)) -
      x * (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.cos (x * Real.cos θ)) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin (x * Real.cos θ)) := by
    have h1 : IntervalIntegrable (fun θ => x * Real.cos (x * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => x * ((Real.cos θ) ^ 2 * Real.cos (x * Real.cos θ))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun θ => Real.cos θ * Real.sin (x * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hfeq : f = fun θ => (x * Real.cos (x * Real.cos θ) - x * ((Real.cos θ) ^ 2 * Real.cos (x * Real.cos θ))) -
        Real.cos θ * Real.sin (x * Real.cos θ) := by ext θ; dsimp only [f]; ring
    rw [hfeq, intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hlin] at hftc
  have hsc : (1 / (2 * Real.pi)) * (x * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)) -
      x * (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 * Real.cos (x * Real.cos θ)) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin (x * Real.cos θ))) = 0 := by
    rw [hftc, mul_zero]
  ring_nf at hsc ⊢
  linarith

end C100a
