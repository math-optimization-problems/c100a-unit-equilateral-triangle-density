module

public import C100a.BochnerCheck
public import C100a.PlaneGeom
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open MeasureTheory FourierTransform Real Filter Topology

noncomputable def gEps1 (ε t : ℝ) : ℝ := Real.exp (-Real.pi * ε * t ^ 2)

noncomputable def wEps1 (ε x : ℝ) : ℝ := (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * x ^ 2 / ε)

noncomputable def gEps2 (ε : ℝ) (ξ : ℝ × ℝ) : ℝ := gEps1 ε ξ.1 * gEps1 ε ξ.2
noncomputable def wEps2 (ε : ℝ) (z : ℝ × ℝ) : ℝ := wEps1 ε z.1 * wEps1 ε z.2

noncomputable def autocorr2 (h : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ℝ :=
  ∫ y : ℝ × ℝ, h (y.1 + v.1, y.2 + v.2) * h y

noncomputable def radAutocorr2 (h : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), autocorr2 h (r * Real.cos θ, r * Real.sin θ)

lemma gEps1_pos (ε t : ℝ) : 0 < gEps1 ε t := Real.exp_pos _
lemma wEps1_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < wEps1 ε x := by unfold wEps1; positivity
lemma gEps2_pos (ε : ℝ) (ξ : ℝ × ℝ) : 0 < gEps2 ε ξ := mul_pos (gEps1_pos _ _) (gEps1_pos _ _)
lemma wEps2_pos {ε : ℝ} (hε : 0 < ε) (z : ℝ × ℝ) : 0 < wEps2 ε z := mul_pos (wEps1_pos hε _) (wEps1_pos hε _)

lemma integrable_gEps1 {ε : ℝ} (hε : 0 < ε) : Integrable (gEps1 ε) volume := by
  have h1 := integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hε)
  have heq : gEps1 ε = fun x => Real.exp (-(Real.pi * ε) * x ^ 2) := by ext x; unfold gEps1; congr 1; ring
  rw [heq]; exact h1

lemma integrable_wEps1 {ε : ℝ} (hε : 0 < ε) : Integrable (wEps1 ε) volume := by
  have h1 := (integrable_exp_neg_mul_sq (div_pos Real.pi_pos hε)).const_mul (Real.sqrt ε)⁻¹
  have heq : wEps1 ε = fun x => (Real.sqrt ε)⁻¹ * Real.exp (-(Real.pi / ε) * x ^ 2) := by
    ext x; unfold wEps1; congr 2; ring
  rw [heq]; exact h1

lemma integral_wEps1 {ε : ℝ} (hε : 0 < ε) : ∫ x : ℝ, wEps1 ε x = 1 := by
  have heq : wEps1 ε = fun x => (Real.sqrt ε)⁻¹ * Real.exp (-(Real.pi / ε) * x ^ 2) := by
    ext x; unfold wEps1; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian (Real.pi / ε)]
  have h1 : Real.pi / (Real.pi / ε) = ε := by field_simp [Real.pi_ne_zero]
  rw [h1]
  have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  field_simp

lemma integral_gEps1_mul_cos {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ∫ t : ℝ, gEps1 ε t * Real.cos (2 * Real.pi * t * y) = wEps1 ε y := by
  have hre : (𝓕 (fun t : ℝ => (gEps1 ε t : ℂ)) y).re =
      ∫ t : ℝ, gEps1 ε t * Real.cos (2 * Real.pi * t * y) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hcomp : Integrable (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) * (gEps1 ε t : ℂ)) volume := by
      refine (integrable_gEps1 hε).norm.mono' ?_ ?_
      · exact (by fun_prop : Continuous _).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (integrable_gEps1 hε).aestronglyMeasurable)
      · filter_upwards with t
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hsmul : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) • (gEps1 ε t : ℂ)) =
        fun t => Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) * (gEps1 ε t : ℂ) := rfl
    rw [hsmul, ← Complex.reCLM_apply, (ContinuousLinearMap.integral_comp_comm Complex.reCLM hcomp).symm]
    apply integral_congr_ae; filter_upwards with t
    change (Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) * (gEps1 ε t : ℂ)).re =
      gEps1 ε t * Real.cos (2 * Real.pi * t * y)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
    have harg : -2 * Real.pi * t * y = -(2 * Real.pi * t * y) := by ring
    rw [harg, Real.cos_neg, mul_comm]
  rw [← hre]
  have hfn : (fun t : ℝ => (gEps1 ε t : ℂ)) = fun t : ℝ => Complex.exp (-↑Real.pi * (ε : ℂ) * (t : ℂ) ^ 2) := by
    ext t; unfold gEps1
    have : ((-Real.pi * ε * t ^ 2 : ℝ) : ℂ) = -↑Real.pi * (ε : ℂ) * (t : ℂ) ^ 2 := by push_cast; ring
    rw [← this, Complex.ofReal_exp]
  rw [hfn, congrFun (fourier_gaussian_pi (b := (ε : ℂ)) (by simpa using hε)) y]
  have hcpow : ((ε : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt ε : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hε.le]; norm_num
  have hexp : Complex.exp (-↑Real.pi / (ε : ℂ) * (y : ℂ) ^ 2) = ((Real.exp (-Real.pi * y ^ 2 / ε) : ℝ) : ℂ) := by
    have : ((-Real.pi * y ^ 2 / ε : ℝ) : ℂ) = -↑Real.pi / (ε : ℂ) * (y : ℂ) ^ 2 := by push_cast; ring
    rw [← this, Complex.ofReal_exp]
  rw [hcpow, hexp]; unfold wEps1
  rw [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma integral_gEps1_mul_sin {ε : ℝ} (y : ℝ) :
    ∫ t : ℝ, gEps1 ε t * Real.sin (2 * Real.pi * t * y) = 0 := by
  have hodd : ∀ t : ℝ, gEps1 ε (-t) * Real.sin (2 * Real.pi * (-t) * y) =
      -(gEps1 ε t * Real.sin (2 * Real.pi * t * y)) := by
    intro t
    have hg : gEps1 ε (-t) = gEps1 ε t := by unfold gEps1; ring_nf
    have hs : Real.sin (2 * Real.pi * (-t) * y) = -Real.sin (2 * Real.pi * t * y) := by
      have : 2 * Real.pi * (-t) * y = -(2 * Real.pi * t * y) := by ring
      rw [this, Real.sin_neg]
    rw [hg, hs, mul_neg]
  have h1 := integral_sub_left_eq_self (fun t => gEps1 ε t * Real.sin (2 * Real.pi * t * y)) volume 0
  simp only [zero_sub] at h1
  have h2 : ∫ t : ℝ, gEps1 ε (-t) * Real.sin (2 * Real.pi * (-t) * y) =
      -(∫ t : ℝ, gEps1 ε t * Real.sin (2 * Real.pi * t * y)) := by
    simp_rw [hodd]; exact integral_neg _
  linarith

lemma integrable_gEps2 {ε : ℝ} (hε : 0 < ε) : Integrable (gEps2 ε) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (integrable_gEps1 hε).mul_prod (integrable_gEps1 hε)

lemma integrable_wEps2 {ε : ℝ} (hε : 0 < ε) : Integrable (wEps2 ε) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (integrable_wEps1 hε).mul_prod (integrable_wEps1 hε)

lemma integral_wEps2 {ε : ℝ} (hε : 0 < ε) : ∫ z : ℝ × ℝ, wEps2 ε z = 1 := by
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact integrable_wEps2 hε)]
  unfold wEps2
  simp_rw [integral_const_mul, integral_wEps1 hε, mul_one]
  exact integral_wEps1 hε

lemma integral_gEps2_mul_cos {ε : ℝ} (hε : 0 < ε) (z : ℝ × ℝ) :
    ∫ ξ : ℝ × ℝ, gEps2 ε ξ * Real.cos (2 * Real.pi * (ξ.1 * z.1 + ξ.2 * z.2)) = wEps2 ε z := by
  have hint : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Real.cos (2 * Real.pi * (ξ.1 * z.1 + ξ.2 * z.2))) volume := by
    refine (integrable_gEps2 hε).mono' ((integrable_gEps2 hε).aestronglyMeasurable.mul (by fun_prop)) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps2_pos ε ξ)]
    exact mul_le_of_le_one_right (gEps2_pos ε ξ).le (Real.abs_cos_le_one _)
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ x : ℝ, (∫ y : ℝ, gEps2 ε (x, y) * Real.cos (2 * Real.pi * (x * z.1 + y * z.2))) =
      gEps1 ε x * Real.cos (2 * Real.pi * x * z.1) * wEps1 ε z.2 := by
    intro x
    have hsplit : (fun y : ℝ => gEps2 ε (x, y) * Real.cos (2 * Real.pi * (x * z.1 + y * z.2))) =
        fun y => (gEps1 ε x * Real.cos (2 * Real.pi * x * z.1)) * (gEps1 ε y * Real.cos (2 * Real.pi * y * z.2)) -
                 (gEps1 ε x * Real.sin (2 * Real.pi * x * z.1)) * (gEps1 ε y * Real.sin (2 * Real.pi * y * z.2)) := by
      ext y; unfold gEps2
      have ha : 2 * Real.pi * (x * z.1 + y * z.2) = 2 * Real.pi * x * z.1 + 2 * Real.pi * y * z.2 := by ring
      rw [ha, Real.cos_add]; ring
    have hc_int : Integrable (fun y : ℝ => gEps1 ε y * Real.cos (2 * Real.pi * y * z.2)) volume := by
      refine (integrable_gEps1 hε).mono' ((integrable_gEps1 hε).aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with y; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps1_pos ε y)]
      exact mul_le_of_le_one_right (gEps1_pos ε y).le (Real.abs_cos_le_one _)
    have hs_int : Integrable (fun y : ℝ => gEps1 ε y * Real.sin (2 * Real.pi * y * z.2)) volume := by
      refine (integrable_gEps1 hε).mono' ((integrable_gEps1 hε).aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with y; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps1_pos ε y)]
      exact mul_le_of_le_one_right (gEps1_pos ε y).le (Real.abs_sin_le_one _)
    rw [hsplit, integral_sub (hc_int.const_mul _) (hs_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_gEps1_mul_cos hε z.2,
        integral_gEps1_mul_sin z.2, mul_zero, sub_zero]
  simp_rw [hinner, integral_mul_const, integral_gEps1_mul_cos hε z.1]
  rfl

theorem radial_cos_avg_eq_besselJ0 (ξ : ℝ × ℝ) (r : ℝ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * Real.pi * (ξ.1 * (r * Real.cos θ) + ξ.2 * (r * Real.sin θ))) =
    besselJ0 (2 * Real.pi * r * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)) := by
  rw [← besselJ0Int_eq_besselJ0]
  unfold besselJ0Int
  by_cases h0 : ξ.1 ^ 2 + ξ.2 ^ 2 = 0
  · have hx : ξ.1 = 0 := by nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2]
    have hy : ξ.2 = 0 := by nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2]
    simp [hx, hy]
  · set ρ := Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    have hρ2 : ρ ^ 2 = ξ.1 ^ 2 + ξ.2 ^ 2 := Real.sq_sqrt (by positivity)
    set c := ξ.1 / ρ
    set s := ξ.2 / ρ
    have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; field_simp [hρpos.ne']; linarith
    have hc1 : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
    have hφ : ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
      by_cases hs : 0 ≤ s
      · refine ⟨Real.arccos c, Real.cos_arccos hc1.1 hc1.2, ?_⟩
        rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs]
      · refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc1.1 hc1.2], ?_⟩
        rw [Real.sin_neg, Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith,
            Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs)]; ring
    rcases hφ with ⟨φ, hcosφ, hsinφ⟩
    have harg : ∀ θ : ℝ, 2 * Real.pi * (ξ.1 * (r * Real.cos θ) + ξ.2 * (r * Real.sin θ)) =
        2 * Real.pi * r * ρ * Real.cos (θ - φ) := by
      intro θ
      rw [Real.cos_sub, hcosφ, hsinφ]
      dsimp only [c, s]; field_simp [hρpos.ne']
    simp_rw [harg]
    congr 1
    have hper : Function.Periodic (fun θ : ℝ => Real.cos (2 * Real.pi * r * ρ * Real.cos θ)) (2 * Real.pi) := by
      intro θ; simp [Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-φ) 0
    have hcomp : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * Real.pi * r * ρ * Real.cos (θ - φ)) =
        ∫ θ in (0 + (-φ))..(2 * Real.pi + (-φ)), Real.cos (2 * Real.pi * r * ρ * Real.cos θ) := by
      have h1 := intervalIntegral.integral_comp_add_right (f := fun θ => Real.cos (2 * Real.pi * r * ρ * Real.cos θ))
        (-φ) (a := (0 : ℝ)) (b := 2 * Real.pi)
      simpa [sub_eq_add_neg] using h1
    rw [hcomp, zero_add, add_comm (2 * Real.pi) (-φ), hshift, zero_add]

theorem tendsto_wEps2_conv {F : ℝ × ℝ → ℝ} (hcont : Continuous F)
    {M : ℝ} (hbd : ∀ z, |F z| ≤ M) (v : ℝ × ℝ) :
    Tendsto (fun ε : ℝ => ∫ z : ℝ × ℝ, wEps2 ε z * F (z.1 + v.1, z.2 + v.2)) (𝓝[>] 0) (𝓝 (F v)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hbd (0, 0))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (η / 2) (by linarith)
  have htail1 : ∀ ε : ℝ, 0 < ε → ∫ x in {x : ℝ | δ / 2 ≤ |x|}, wEps1 ε x ≤
      (16 * ε) / (Real.pi * δ ^ 2) := by
    intro ε hε
    have h2ε : 0 < 2 * ε := by linarith
    have hbd_fn : ∀ x ∈ {x : ℝ | δ / 2 ≤ |x|},
        wEps1 ε x ≤ ((16 * ε) / (Real.pi * δ ^ 2)) * wEps1 (2 * ε) x := by
      intro x hx
      have hx2 : δ ^ 2 / 4 ≤ x ^ 2 := by
        have h1 : δ / 2 ≤ |x| := hx
        have h2 : (δ / 2) ^ 2 ≤ |x| ^ 2 := sq_le_sq' (by linarith) h1
        rw [sq_abs] at h2; linarith
      have hu_le : Real.pi * δ ^ 2 / (8 * ε) ≤ Real.pi * x ^ 2 / (2 * ε) := by
        have hnum : Real.pi * (δ ^ 2 / 4) ≤ Real.pi * x ^ 2 :=
          mul_le_mul_of_nonneg_left hx2 Real.pi_pos.le
        have hdiv := div_le_div_of_nonneg_right hnum h2ε.le
        linarith [show Real.pi * (δ ^ 2 / 4) / (2 * ε) = Real.pi * δ ^ 2 / (8 * ε) by ring]
      have hexp_ge : Real.pi * δ ^ 2 / (8 * ε) ≤ Real.exp (Real.pi * x ^ 2 / (2 * ε)) :=
        le_trans (by linarith [Real.add_one_le_exp (Real.pi * δ ^ 2 / (8 * ε))]) (Real.exp_le_exp.mpr hu_le)
      have hexp_inv : Real.exp (-Real.pi * x ^ 2 / (2 * ε)) ≤ (8 * ε) / (Real.pi * δ ^ 2) := by
        have hneg : -Real.pi * x ^ 2 / (2 * ε) = -(Real.pi * x ^ 2 / (2 * ε)) := by ring
        rw [hneg, Real.exp_neg]
        have hinv := inv_anti₀ (by positivity : 0 < Real.pi * δ ^ 2 / (8 * ε)) hexp_ge
        rwa [inv_div] at hinv
      have hsq_le : (Real.sqrt ε)⁻¹ ≤ 2 * (Real.sqrt (2 * ε))⁻¹ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hsq2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have h1 : (1 : ℝ) ≤ 2 * (Real.sqrt 2)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hsq2p]; exact hsq2
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.sqrt_nonneg ε))
        linarith
      have hsplit_exp : Real.exp (-Real.pi * x ^ 2 / ε) =
          Real.exp (-Real.pi * x ^ 2 / (2 * ε)) * Real.exp (-Real.pi * x ^ 2 / (2 * ε)) := by
        rw [← Real.exp_add]; congr 1; ring
      unfold wEps1
      rw [hsplit_exp]
      have he_pos : 0 < Real.exp (-Real.pi * x ^ 2 / (2 * ε)) := Real.exp_pos _
      calc (Real.sqrt ε)⁻¹ * (Real.exp (-Real.pi * x ^ 2 / (2 * ε)) * Real.exp (-Real.pi * x ^ 2 / (2 * ε)))
          ≤ (2 * (Real.sqrt (2 * ε))⁻¹) * (((8 * ε) / (Real.pi * δ ^ 2)) * Real.exp (-Real.pi * x ^ 2 / (2 * ε))) :=
            mul_le_mul hsq_le (mul_le_mul_of_nonneg_right hexp_inv he_pos.le) (by positivity) (by positivity)
        _ = (16 * ε) / (Real.pi * δ ^ 2) * ((Real.sqrt (2 * ε))⁻¹ * Real.exp (-Real.pi * x ^ 2 / (2 * ε))) := by ring
    have hset : ∫ x in {x : ℝ | δ / 2 ≤ |x|}, wEps1 ε x ≤
        ∫ x in {x : ℝ | δ / 2 ≤ |x|}, ((16 * ε) / (Real.pi * δ ^ 2)) * wEps1 (2 * ε) x :=
      setIntegral_mono_on (integrable_wEps1 hε).integrableOn ((integrable_wEps1 h2ε).const_mul _).integrableOn
        (measurableSet_le measurable_const continuous_abs.measurable) hbd_fn
    have hfull : ∫ x in {x : ℝ | δ / 2 ≤ |x|}, ((16 * ε) / (Real.pi * δ ^ 2)) * wEps1 (2 * ε) x ≤
        ∫ x : ℝ, ((16 * ε) / (Real.pi * δ ^ 2)) * wEps1 (2 * ε) x :=
      setIntegral_le_integral ((integrable_wEps1 h2ε).const_mul _)
        (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (wEps1_pos h2ε x).le)
    have hfull2 : ∫ x : ℝ, ((16 * ε) / (Real.pi * δ ^ 2)) * wEps1 (2 * ε) x = (16 * ε) / (Real.pi * δ ^ 2) := by
      rw [integral_const_mul, integral_wEps1 h2ε, mul_one]
    exact le_trans hset (hfull.trans_eq hfull2)
  set C := 2 * (2 * M + 1) * (16 / (Real.pi * δ ^ 2))
  have hCpos : 0 < C := by positivity
  refine ⟨η / (4 * C), by positivity, fun ε hε_mem hε_dist => ?_⟩
  have hε : 0 < ε := hε_mem
  have hε_lt : ε < η / (4 * C) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hε_dist; exact hε_dist
  have hFint : Integrable (fun z : ℝ × ℝ => wEps2 ε z * F (z.1 + v.1, z.2 + v.2)) volume := by
    refine ((integrable_wEps2 hε).const_mul M).mono'
      ((integrable_wEps2 hε).aestronglyMeasurable.mul (hcont.comp (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wEps2_pos hε z), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbd _) (wEps2_pos hε z).le
  have hdiff : (∫ z : ℝ × ℝ, wEps2 ε z * F (z.1 + v.1, z.2 + v.2)) - F v =
      ∫ z : ℝ × ℝ, wEps2 ε z * (F (z.1 + v.1, z.2 + v.2) - F v) := by
    have h1 : F v = ∫ z : ℝ × ℝ, wEps2 ε z * F v := by rw [integral_mul_const, integral_wEps2 hε, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub hFint ((integrable_wEps2 hε).mul_const (F v))]
    congr 1; ext z; ring
  rw [Real.dist_eq, hdiff]
  have hle_abs : |∫ z : ℝ × ℝ, wEps2 ε z * (F (z.1 + v.1, z.2 + v.2) - F v)| ≤
      ∫ z : ℝ × ℝ, wEps2 ε z * |F (z.1 + v.1, z.2 + v.2) - F v| := by
    refine le_trans abs_integral_le_integral_abs ?_
    refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
    dsimp only; rw [abs_mul, abs_of_pos (wEps2_pos hε z)]
  let S1 : Set ℝ := {x : ℝ | δ / 2 ≤ |x|}
  have hS1m : MeasurableSet S1 := measurableSet_le measurable_const continuous_abs.measurable
  have hpt : ∀ z : ℝ × ℝ, wEps2 ε z * |F (z.1 + v.1, z.2 + v.2) - F v| ≤
      (η / 2) * wEps2 ε z + (2 * M) * (S1.indicator (wEps1 ε) z.1 * wEps1 ε z.2 +
        wEps1 ε z.1 * S1.indicator (wEps1 ε) z.2) := by
    intro z
    have hw2_eq : wEps1 ε z.1 * wEps1 ε z.2 = wEps2 ε z := rfl
    by_cases hz1 : |z.1| < δ / 2
    · by_cases hz2 : |z.2| < δ / 2
      · have hdist : dist (z.1 + v.1, z.2 + v.2) v < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [add_sub_cancel_right]
          exact max_lt (lt_trans hz1 (by linarith)) (lt_trans hz2 (by linarith))
        have hFlt := hδ hdist
        rw [Real.dist_eq] at hFlt
        have h1 : wEps2 ε z * |F (z.1 + v.1, z.2 + v.2) - F v| ≤ (η / 2) * wEps2 ε z := by
          nlinarith [wEps2_pos hε z]
        have h2 : 0 ≤ (2 * M) * (S1.indicator (wEps1 ε) z.1 * wEps1 ε z.2 + wEps1 ε z.1 * S1.indicator (wEps1 ε) z.2) := by
          refine mul_nonneg (by linarith) (add_nonneg ?_ ?_)
          · exact mul_nonneg (Set.indicator_nonneg (fun x _ => (wEps1_pos hε x).le) _) (wEps1_pos hε _).le
          · exact mul_nonneg (wEps1_pos hε _).le (Set.indicator_nonneg (fun x _ => (wEps1_pos hε x).le) _)
        linarith
      · have hmem : z.2 ∈ S1 := not_lt.mp hz2
        have hF2M : |F (z.1 + v.1, z.2 + v.2) - F v| ≤ 2 * M :=
          le_trans (abs_sub _ _) (by linarith [hbd (z.1 + v.1, z.2 + v.2), hbd v])
        have hind : S1.indicator (wEps1 ε) z.2 = wEps1 ε z.2 := Set.indicator_of_mem hmem _
        have hnn1 : 0 ≤ S1.indicator (wEps1 ε) z.1 * wEps1 ε z.2 :=
          mul_nonneg (Set.indicator_nonneg (fun x _ => (wEps1_pos hε x).le) _) (wEps1_pos hε _).le
        rw [hind, hw2_eq]
        nlinarith [wEps2_pos hε z, hF2M, hnn1]
    · have hmem : z.1 ∈ S1 := not_lt.mp hz1
      have hF2M : |F (z.1 + v.1, z.2 + v.2) - F v| ≤ 2 * M :=
        le_trans (abs_sub _ _) (by linarith [hbd (z.1 + v.1, z.2 + v.2), hbd v])
      have hind : S1.indicator (wEps1 ε) z.1 = wEps1 ε z.1 := Set.indicator_of_mem hmem _
      have hnn2 : 0 ≤ wEps1 ε z.1 * S1.indicator (wEps1 ε) z.2 :=
        mul_nonneg (wEps1_pos hε _).le (Set.indicator_nonneg (fun x _ => (wEps1_pos hε x).le) _)
      rw [hind, hw2_eq]
      nlinarith [wEps2_pos hε z, hF2M, hnn2]
  have hint_t1 : Integrable (fun z : ℝ × ℝ => S1.indicator (wEps1 ε) z.1 * wEps1 ε z.2) volume := by
    rw [Measure.volume_eq_prod]; exact ((integrable_wEps1 hε).indicator hS1m).mul_prod (integrable_wEps1 hε)
  have hint_t2 : Integrable (fun z : ℝ × ℝ => wEps1 ε z.1 * S1.indicator (wEps1 ε) z.2) volume := by
    rw [Measure.volume_eq_prod]; exact (integrable_wEps1 hε).mul_prod ((integrable_wEps1 hε).indicator hS1m)
  have hint_lhs : Integrable (fun z : ℝ × ℝ => wEps2 ε z * |F (z.1 + v.1, z.2 + v.2) - F v|) volume := by
    have h1 := (hFint.sub ((integrable_wEps2 hε).mul_const (F v))).abs
    refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul, abs_of_pos (wEps2_pos hε z)]
  have hint_t12 : Integrable (fun z : ℝ × ℝ => S1.indicator (wEps1 ε) z.1 * wEps1 ε z.2 +
      wEps1 ε z.1 * S1.indicator (wEps1 ε) z.2) volume := hint_t1.add hint_t2
  have hint_rhs : Integrable (fun z : ℝ × ℝ => (η / 2) * wEps2 ε z +
      (2 * M) * (S1.indicator (wEps1 ε) z.1 * wEps1 ε z.2 + wEps1 ε z.1 * S1.indicator (wEps1 ε) z.2)) volume :=
    ((integrable_wEps2 hε).const_mul (η / 2)).add (hint_t12.const_mul (2 * M))
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add ((integrable_wEps2 hε).const_mul _) (hint_t12.const_mul _),
      integral_const_mul, integral_wEps2 hε, mul_one, integral_const_mul,
      integral_add hint_t1 hint_t2] at hmono
  have hi1 : ∫ z : ℝ × ℝ, S1.indicator (wEps1 ε) z.1 * wEps1 ε z.2 = ∫ x in S1, wEps1 ε x := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    simp_rw [integral_const_mul, integral_wEps1 hε, mul_one]
    exact integral_indicator hS1m
  have hi2 : ∫ z : ℝ × ℝ, wEps1 ε z.1 * S1.indicator (wEps1 ε) z.2 = ∫ x in S1, wEps1 ε x := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    simp_rw [integral_const_mul, integral_indicator hS1m, integral_mul_const, integral_wEps1 hε, one_mul]
  rw [hi1, hi2] at hmono
  have ht := htail1 ε hε
  have hCε : (2 * M) * ((16 * ε) / (Real.pi * δ ^ 2) + (16 * ε) / (Real.pi * δ ^ 2)) < η / 2 := by
    have h1 : (2 * M) * ((16 * ε) / (Real.pi * δ ^ 2) + (16 * ε) / (Real.pi * δ ^ 2)) ≤ C * ε := by
      have hsub : C * ε - (2 * M) * ((16 * ε) / (Real.pi * δ ^ 2) + (16 * ε) / (Real.pi * δ ^ 2)) =
          32 * ε / (Real.pi * δ ^ 2) := by dsimp only [C]; ring
      have hpos32 : 0 ≤ 32 * ε / (Real.pi * δ ^ 2) := by positivity
      linarith
    have h2 : C * ε < η / 4 := by
      have := mul_lt_mul_of_pos_left hε_lt hCpos
      rwa [show C * (η / (4 * C)) = η / 4 by field_simp [hCpos.ne']] at this
    linarith
  have h2M_nn : 0 ≤ 2 * M := by linarith
  linarith [hle_abs, hmono, mul_le_mul_of_nonneg_left (add_le_add ht ht) h2M_nn]

end C100a
