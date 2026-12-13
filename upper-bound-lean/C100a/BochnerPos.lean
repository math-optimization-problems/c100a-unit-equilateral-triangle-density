module

public import C100a.GaussBochner
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open MeasureTheory Real Filter Topology Set

lemma continuous_and_bounded_autocorr2 {h : ℝ × ℝ → ℝ} (hc : Continuous h)
    (hsupp : HasCompactSupport h) :
    Continuous (autocorr2 h) ∧ ∃ M : ℝ, ∀ z, |autocorr2 h z| ≤ M := by
  have hhint : Integrable h volume := hc.integrable_of_hasCompactSupport hsupp
  obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hc
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB (0, 0))
  have hcont : Continuous (autocorr2 h) := by
    refine continuous_of_dominated (bound := fun y => B * |h y|) ?_ ?_ (hhint.abs.const_mul B) ?_
    · intro z
      exact ((hc.comp (by fun_prop : Continuous fun y : ℝ × ℝ => (y.1 + z.1, y.2 + z.2))).mul hc).aestronglyMeasurable
    · intro z; filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hB (y.1 + z.1, y.2 + z.2)) (abs_nonneg _)
    · filter_upwards with y
      have h1 : Continuous (fun z : ℝ × ℝ => (y.1 + z.1, y.2 + z.2)) := by fun_prop
      exact (hc.comp h1).mul continuous_const
  refine ⟨hcont, B * ∫ y : ℝ × ℝ, |h y|, fun z => ?_⟩
  unfold autocorr2
  calc |∫ y : ℝ × ℝ, h (y.1 + z.1, y.2 + z.2) * h y|
      ≤ ∫ y : ℝ × ℝ, |h (y.1 + z.1, y.2 + z.2) * h y| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ × ℝ, B * |h y| := by
        refine integral_mono ?_ (hhint.abs.const_mul B) fun y => ?_
        · refine (hhint.abs.const_mul B).mono' ?_ ?_
          · exact (((hc.comp (by fun_prop : Continuous fun y : ℝ × ℝ => (y.1 + z.1, y.2 + z.2))).mul hc).abs).aestronglyMeasurable
          · filter_upwards with y; rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hB _) (abs_nonneg _)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hB _) (abs_nonneg _)
    _ = B * ∫ y : ℝ × ℝ, |h y| := integral_const_mul B _

lemma fourier_fubini_shift {ε : ℝ} (hε : 0 < ε) {h : ℝ × ℝ → ℝ} (hc : Continuous h)
    (hsupp : HasCompactSupport h) (v : ℝ × ℝ) :
    ∫ ξ : ℝ × ℝ, gEps2 ε ξ *
      ((∫ x : ℝ × ℝ, h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2 +
       (∫ x : ℝ × ℝ, h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2) *
      Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2)) =
    ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + v.1, z.2 + v.2) := by
  have hhint : Integrable h volume := hc.integrable_of_hasCompactSupport hsupp
  have hsq : ∀ ξ : ℝ × ℝ,
      (∫ x : ℝ × ℝ, h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2 +
      (∫ x : ℝ × ℝ, h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2 =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), h p.1 * h p.2 *
        Real.cos (2 * Real.pi * ((p.1.1 - p.2.1) * ξ.1 + (p.1.2 - p.2.2) * ξ.2)) := by
    intro ξ
    have hcI : Integrable (fun x : ℝ × ℝ => h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) volume := by
      refine hhint.abs.mono' (hc.aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with x; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsI : Integrable (fun x : ℝ × ℝ => h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) volume := by
      refine hhint.abs.mono' (hc.aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with x; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hprod_c := hcI.mul_prod hcI
    have hprod_s := hsI.mul_prod hsI
    have h1 : (∫ x : ℝ × ℝ, h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2 =
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (h p.1 * Real.cos (2 * Real.pi * (p.1.1 * ξ.1 + p.1.2 * ξ.2))) *
          (h p.2 * Real.cos (2 * Real.pi * (p.2.1 * ξ.1 + p.2.2 * ξ.2))) := by
      have hc := integral_prod_mul (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure (ℝ × ℝ)))
        (fun x : ℝ × ℝ => h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2)))
        (fun x : ℝ × ℝ => h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2)))
      rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), hc, sq]
    have h2 : (∫ x : ℝ × ℝ, h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2 =
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (h p.1 * Real.sin (2 * Real.pi * (p.1.1 * ξ.1 + p.1.2 * ξ.2))) *
          (h p.2 * Real.sin (2 * Real.pi * (p.2.1 * ξ.1 + p.2.2 * ξ.2))) := by
      have hs := integral_prod_mul (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure (ℝ × ℝ)))
        (fun x : ℝ × ℝ => h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2)))
        (fun x : ℝ × ℝ => h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2)))
      rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), hs, sq]
    rw [h1, h2, Measure.volume_eq_prod, ← integral_add hprod_c hprod_s]
    congr 1; ext ⟨x, y⟩
    have harg : 2 * Real.pi * ((x.1 - y.1) * ξ.1 + (x.2 - y.2) * ξ.2) =
        2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2) - 2 * Real.pi * (y.1 * ξ.1 + y.2 * ξ.2) := by ring
    rw [harg, Real.cos_sub]; ring
  simp_rw [hsq]
  have hprod_int : Integrable (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      gEps2 ε q.1 * (h q.2.1 * h q.2.2 *
        Real.cos (2 * Real.pi * ((q.2.1.1 - q.2.2.1) * q.1.1 + (q.2.1.2 - q.2.2.2) * q.1.2))) *
        Real.cos (2 * Real.pi * (q.1.1 * v.1 + q.1.2 * v.2)))
      ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))) := by
    have hdom : Integrable (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        gEps2 ε q.1 * (|h q.2.1| * |h q.2.2|))
        ((volume : Measure (ℝ × ℝ)).prod ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)))) :=
      (integrable_gEps2 hε).mul_prod (hhint.abs.mul_prod hhint.abs)
    refine hdom.mono' ?_ ?_
    · exact (((integrable_gEps2 hε).aestronglyMeasurable.comp_fst).mul
        ((((hc.comp continuous_fst).comp continuous_snd).mul ((hc.comp continuous_snd).comp continuous_snd)).mul
          (by fun_prop)).aestronglyMeasurable).mul (by fun_prop)
    · filter_upwards with ⟨ξ, x, y⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (gEps2_pos ε ξ)]
      have h1 : |Real.cos (2 * Real.pi * ((x.1 - y.1) * ξ.1 + (x.2 - y.2) * ξ.2))| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2))| ≤ 1 := Real.abs_cos_le_one _
      have hnn : 0 ≤ |h x| * |h y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have h3 : gEps2 ε ξ * (|h x| * |h y| * |Real.cos (2 * Real.pi * ((x.1 - y.1) * ξ.1 + (x.2 - y.2) * ξ.2))|) *
          |Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2))| ≤ gEps2 ε ξ * (|h x| * |h y|) := by
        calc gEps2 ε ξ * (|h x| * |h y| * |Real.cos (2 * Real.pi * ((x.1 - y.1) * ξ.1 + (x.2 - y.2) * ξ.2))|) *
              |Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2))|
            ≤ gEps2 ε ξ * (|h x| * |h y| * 1) * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hnn) (gEps2_pos ε ξ).le) h2 (abs_nonneg _)
                  (mul_nonneg (gEps2_pos ε ξ).le (mul_nonneg hnn zero_le_one))
          _ = gEps2 ε ξ * (|h x| * |h y|) := by ring
      exact h3
  have hpull : ∀ ξ : ℝ × ℝ,
      gEps2 ε ξ *
        (∫ p : (ℝ × ℝ) × (ℝ × ℝ), h p.1 * h p.2 *
          Real.cos (2 * Real.pi * ((p.1.1 - p.2.1) * ξ.1 + (p.1.2 - p.2.2) * ξ.2))) *
        Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2)) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), gEps2 ε ξ * (h p.1 * h p.2 *
        Real.cos (2 * Real.pi * ((p.1.1 - p.2.1) * ξ.1 + (p.1.2 - p.2.2) * ξ.2))) *
        Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2)) := by
    intro ξ
    rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
    congr 1; ext p; ring
  simp_rw [hpull]
  have hswap_big : (∫ ξ : ℝ × ℝ, ∫ p : (ℝ × ℝ) × (ℝ × ℝ), gEps2 ε ξ * (h p.1 * h p.2 *
      Real.cos (2 * Real.pi * ((p.1.1 - p.2.1) * ξ.1 + (p.1.2 - p.2.2) * ξ.2))) *
      Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2))) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), ∫ ξ : ℝ × ℝ, gEps2 ε ξ * (h p.1 * h p.2 *
        Real.cos (2 * Real.pi * ((p.1.1 - p.2.1) * ξ.1 + (p.1.2 - p.2.2) * ξ.2))) *
        Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2)) := by
    have h1 := integral_integral_swap
      (f := fun (ξ : ℝ × ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) => gEps2 ε ξ * (h p.1 * h p.2 *
        Real.cos (2 * Real.pi * ((p.1.1 - p.2.1) * ξ.1 + (p.1.2 - p.2.2) * ξ.2))) *
        Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2))) hprod_int
    simpa only [← Measure.volume_eq_prod] using h1
  rw [hswap_big]
  have hinner : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      (∫ ξ : ℝ × ℝ, gEps2 ε ξ * (h p.1 * h p.2 *
        Real.cos (2 * Real.pi * ((p.1.1 - p.2.1) * ξ.1 + (p.1.2 - p.2.2) * ξ.2))) *
        Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2))) =
      h p.1 * h p.2 * ((wEps2 ε (p.1.1 - p.2.1 + v.1, p.1.2 - p.2.2 + v.2) +
                        wEps2 ε (p.1.1 - p.2.1 - v.1, p.1.2 - p.2.2 - v.2)) / 2) := by
    intro ⟨x, y⟩
    have hsplit : (fun ξ : ℝ × ℝ => gEps2 ε ξ * (h x * h y *
        Real.cos (2 * Real.pi * ((x.1 - y.1) * ξ.1 + (x.2 - y.2) * ξ.2))) *
        Real.cos (2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2))) =
        fun ξ => (h x * h y / 2) *
          (gEps2 ε ξ * Real.cos (2 * Real.pi * (ξ.1 * (x.1 - y.1 + v.1) + ξ.2 * (x.2 - y.2 + v.2))) +
           gEps2 ε ξ * Real.cos (2 * Real.pi * (ξ.1 * (x.1 - y.1 - v.1) + ξ.2 * (x.2 - y.2 - v.2)))) := by
      ext ξ
      have ha : 2 * Real.pi * (ξ.1 * (x.1 - y.1 + v.1) + ξ.2 * (x.2 - y.2 + v.2)) =
          2 * Real.pi * ((x.1 - y.1) * ξ.1 + (x.2 - y.2) * ξ.2) + 2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2) := by ring
      have hb : 2 * Real.pi * (ξ.1 * (x.1 - y.1 - v.1) + ξ.2 * (x.2 - y.2 - v.2)) =
          2 * Real.pi * ((x.1 - y.1) * ξ.1 + (x.2 - y.2) * ξ.2) - 2 * Real.pi * (ξ.1 * v.1 + ξ.2 * v.2) := by ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    rw [hsplit, integral_const_mul]
    have hi1 : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Real.cos (2 * Real.pi * (ξ.1 * (x.1 - y.1 + v.1) + ξ.2 * (x.2 - y.2 + v.2)))) volume := by
      refine (integrable_gEps2 hε).mono' ((integrable_gEps2 hε).aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with ξ; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps2_pos ε ξ)]
      exact mul_le_of_le_one_right (gEps2_pos ε ξ).le (Real.abs_cos_le_one _)
    have hi2 : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Real.cos (2 * Real.pi * (ξ.1 * (x.1 - y.1 - v.1) + ξ.2 * (x.2 - y.2 - v.2)))) volume := by
      refine (integrable_gEps2 hε).mono' ((integrable_gEps2 hε).aestronglyMeasurable.mul (by fun_prop)) ?_
      filter_upwards with ξ; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps2_pos ε ξ)]
      exact mul_le_of_le_one_right (gEps2_pos ε ξ).le (Real.abs_cos_le_one _)
    rw [integral_add hi1 hi2,
      integral_gEps2_mul_cos hε (x.1 - y.1 + v.1, x.2 - y.2 + v.2),
      integral_gEps2_mul_cos hε (x.1 - y.1 - v.1, x.2 - y.2 - v.2)]; ring
  simp_rw [hinner]
  have hw_even : ∀ a b : ℝ, wEps2 ε (-a, -b) = wEps2 ε (a, b) := fun a b => by
    unfold wEps2 wEps1; ring_nf
  have hwle : ∀ z : ℝ × ℝ, wEps2 ε z ≤ (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ := fun z => by
    unfold wEps2 wEps1
    have he1 : Real.exp (-Real.pi * z.1 ^ 2 / ε) ≤ 1 := by
      rw [Real.exp_le_one_iff, show -Real.pi * z.1 ^ 2 / ε = -(Real.pi * z.1 ^ 2 / ε) by ring]
      have h0 : 0 ≤ Real.pi * z.1 ^ 2 / ε := by positivity
      linarith
    have he2 : Real.exp (-Real.pi * z.2 ^ 2 / ε) ≤ 1 := by
      rw [Real.exp_le_one_iff, show -Real.pi * z.2 ^ 2 / ε = -(Real.pi * z.2 ^ 2 / ε) by ring]
      have h0 : 0 ≤ Real.pi * z.2 ^ 2 / ε := by positivity
      linarith
    have hsq : 0 ≤ (Real.sqrt ε)⁻¹ := by positivity
    exact mul_le_mul (mul_le_of_le_one_right hsq he1) (mul_le_of_le_one_right hsq he2)
      (mul_nonneg hsq (Real.exp_pos _).le) hsq
  have hint_shift : ∀ s : ℝ × ℝ,
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 - s.1, p.1.2 - p.2.2 - s.2) =
      ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + s.1, z.2 + s.2) := by
    intro s
    have hbig : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => wEps2 ε q.1 * (h (q.2.1 + (q.1.1 + s.1), q.2.2 + (q.1.2 + s.2)) * h q.2))
        ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
      obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hc
      have hdom : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => wEps2 ε q.1 * (B * |h q.2|))
          ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) :=
        (integrable_wEps2 hε).mul_prod (hhint.abs.const_mul B)
      refine hdom.mono' (((integrable_wEps2 hε).aestronglyMeasurable.comp_fst).mul
          (((hc.comp (by fun_prop)).mul (hc.comp continuous_snd)).aestronglyMeasurable)) ?_
      filter_upwards with ⟨z, y⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wEps2_pos hε z)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hB _) (abs_nonneg _))
        (wEps2_pos hε z).le
    have hrhs : ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + s.1, z.2 + s.2) =
        ∫ y : ℝ × ℝ, ∫ z : ℝ × ℝ, wEps2 ε z * (h (y.1 + (z.1 + s.1), y.2 + (z.2 + s.2)) * h y) := by
      have h1 : ∀ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + s.1, z.2 + s.2) =
          ∫ y : ℝ × ℝ, wEps2 ε z * (h (y.1 + (z.1 + s.1), y.2 + (z.2 + s.2)) * h y) := fun z => by
        unfold autocorr2; rw [← integral_const_mul]
      simp_rw [h1]
      exact integral_integral_swap (f := fun z y => wEps2 ε z * (h (y.1 + (z.1 + s.1), y.2 + (z.2 + s.2)) * h y)) hbig
    rw [hrhs]
    have hswap_xy : ∫ p : (ℝ × ℝ) × (ℝ × ℝ), h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 - s.1, p.1.2 - p.2.2 - s.2) =
        ∫ y : ℝ × ℝ, ∫ x : ℝ × ℝ, h x * h y * wEps2 ε (x.1 - y.1 - s.1, x.2 - y.2 - s.2) := by
      rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ)]
      have hbi : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 - s.1, p.1.2 - p.2.2 - s.2))
          ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
        refine ((hhint.abs.mul_prod hhint.abs).const_mul ((Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹)).mono' ?_ ?_
        · exact (((hc.comp continuous_fst).mul (hc.comp continuous_snd)).aestronglyMeasurable).mul
            (by unfold wEps2 wEps1; fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => wEps2 ε (p.1.1 - p.2.1 - s.1, p.1.2 - p.2.2 - s.2)).aestronglyMeasurable
        · filter_upwards with ⟨x, y⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wEps2_pos hε _), mul_comm ((Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹)]
          exact mul_le_mul_of_nonneg_left (hwle (x.1 - y.1 - s.1, x.2 - y.2 - s.2)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact integral_prod_symm _ hbi
    rw [hswap_xy]
    congr 1; ext y
    have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (fun z : ℝ × ℝ => wEps2 ε (z.1 - y.1 - s.1, z.2 - y.2 - s.2) * (h z * h y)) (y.1 + s.1, y.2 + s.2)
    rw [← Measure.volume_eq_prod ℝ ℝ] at htr
    have h1 : (fun x : ℝ × ℝ => h x * h y * wEps2 ε (x.1 - y.1 - s.1, x.2 - y.2 - s.2)) =
        fun z => wEps2 ε (z.1 - y.1 - s.1, z.2 - y.2 - s.2) * (h z * h y) := by ext z; ring
    rw [h1, ← htr]
    congr 1; ext z
    have hx1 : z.1 + (y.1 + s.1) - y.1 - s.1 = z.1 := by ring
    have hx2 : z.2 + (y.2 + s.2) - y.2 - s.2 = z.2 := by ring
    have hy1 : z.1 + (y.1 + s.1) = y.1 + (z.1 + s.1) := by ring
    have hy2 : z.2 + (y.2 + s.2) = y.2 + (z.2 + s.2) := by ring
    change wEps2 ε (z.1 + (y.1 + s.1) - y.1 - s.1, z.2 + (y.2 + s.2) - y.2 - s.2) * (h (z.1 + (y.1 + s.1), z.2 + (y.2 + s.2)) * h y) = _
    rw [hx1, hx2, hy1, hy2]
  have hbi_pos : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 + v.1, p.1.2 - p.2.2 + v.2))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
    refine ((hhint.abs.mul_prod hhint.abs).const_mul ((Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹)).mono' ?_ ?_
    · exact (((hc.comp continuous_fst).mul (hc.comp continuous_snd)).aestronglyMeasurable).mul
        (by unfold wEps2 wEps1; fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => wEps2 ε (p.1.1 - p.2.1 + v.1, p.1.2 - p.2.2 + v.2)).aestronglyMeasurable
    · filter_upwards with ⟨x, y⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wEps2_pos hε _), mul_comm ((Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hwle _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hbi_neg : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 - v.1, p.1.2 - p.2.2 - v.2))
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
    refine ((hhint.abs.mul_prod hhint.abs).const_mul ((Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹)).mono' ?_ ?_
    · exact (((hc.comp continuous_fst).mul (hc.comp continuous_snd)).aestronglyMeasurable).mul
        (by unfold wEps2 wEps1; fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => wEps2 ε (p.1.1 - p.2.1 - v.1, p.1.2 - p.2.2 - v.2)).aestronglyMeasurable
    · filter_upwards with ⟨x, y⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wEps2_pos hε _), mul_comm ((Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hwle _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsplit2 : (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      h p.1 * h p.2 * ((wEps2 ε (p.1.1 - p.2.1 + v.1, p.1.2 - p.2.2 + v.2) +
                        wEps2 ε (p.1.1 - p.2.1 - v.1, p.1.2 - p.2.2 - v.2)) / 2)) =
      fun p => (1 / 2 : ℝ) * (h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 + v.1, p.1.2 - p.2.2 + v.2) +
                              h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 - v.1, p.1.2 - p.2.2 - v.2)) := by
    ext p; ring
  rw [hsplit2, integral_const_mul, Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), integral_add hbi_pos hbi_neg]
  have hsym : ∫ p : (ℝ × ℝ) × (ℝ × ℝ), h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 + v.1, p.1.2 - p.2.2 + v.2) ∂(volume.prod volume) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), h p.1 * h p.2 * wEps2 ε (p.1.1 - p.2.1 - v.1, p.1.2 - p.2.2 - v.2) ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hbi_pos, integral_prod _ hbi_neg]
    congr 1; ext x; congr 1; ext y
    have ha : -(y.1 - x.1 + v.1) = x.1 - y.1 - v.1 := by ring
    have hb : -(y.2 - x.2 + v.2) = x.2 - y.2 - v.2 := by ring
    rw [← hw_even, ha, hb]; ring
  rw [hsym, ← Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ), hint_shift v]; ring

private lemma list_zipWith_eq_zip_map {α β γ : Type*} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β), List.zipWith f xs ys = (xs.zip ys).map (fun p => f p.1 p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      change f x y :: List.zipWith f xs ys = f x y :: (xs.zip ys).map (fun p => f p.1 p.2)
      rw [list_zipWith_eq_zip_map f xs ys]

theorem bochner_autocorr_nonneg_of_continuous {h : ℝ × ℝ → ℝ} (hc : Continuous h)
    (hsupp : HasCompactSupport h) :
    0 ≤ ((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 h (0, 0) +
      (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq)) pairClassesPQ cInInt).sum := by
  have hhint : Integrable h volume := hc.integrable_of_hasCompactSupport hsupp
  obtain ⟨hΦcont, MΦ, hΦbd⟩ := continuous_and_bounded_autocorr2 hc hsupp
  have hreg_nonneg : ∀ ε : ℝ, 0 < ε →
      0 ≤ ((c0Int : ℝ) / (dRat : ℝ)) * (∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h z) +
        (List.zipWith (fun pq (c : Int) =>
          ((c : ℝ) / (dRat : ℝ)) *
          ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + pqRadius pq * Real.cos θ, z.2 + pqRadius pq * Real.sin θ)))
          pairClassesPQ cInInt).sum := by
    intro ε hε
    let Hsq : ℝ × ℝ → ℝ := fun ξ =>
      (∫ x : ℝ × ℝ, h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2 +
      (∫ x : ℝ × ℝ, h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2
    have hHsq_nn : ∀ ξ, 0 ≤ Hsq ξ := fun ξ => by dsimp only [Hsq]; positivity
    have hHsq_bd : ∀ ξ, Hsq ξ ≤ 2 * (∫ x : ℝ × ℝ, |h x|) ^ 2 := fun ξ => by
      have hc_le : |∫ x : ℝ × ℝ, h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))| ≤ ∫ x : ℝ × ℝ, |h x| := by
        refine le_trans abs_integral_le_integral_abs (integral_mono ?_ hhint.abs fun x => ?_)
        · refine hhint.abs.mono' ((hc.mul (by fun_prop)).abs.aestronglyMeasurable) ?_
          filter_upwards with x; rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have hs_le : |∫ x : ℝ × ℝ, h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))| ≤ ∫ x : ℝ × ℝ, |h x| := by
        refine le_trans abs_integral_le_integral_abs (integral_mono ?_ hhint.abs fun x => ?_)
        · refine hhint.abs.mono' ((hc.mul (by fun_prop)).abs.aestronglyMeasurable) ?_
          filter_upwards with x; rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have h1 : (∫ x : ℝ × ℝ, h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2 ≤ (∫ x : ℝ × ℝ, |h x|) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (∫ x : ℝ × ℝ, h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2)))]) hc_le
      have h2 : (∫ x : ℝ × ℝ, h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) ^ 2 ≤ (∫ x : ℝ × ℝ, |h x|) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (∫ x : ℝ × ℝ, h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2)))]) hs_le
      dsimp only [Hsq]; linarith
    have hHsq_cont : Continuous Hsq := by
      have hcr : Continuous (fun ξ : ℝ × ℝ => ∫ x : ℝ × ℝ, h x * Real.cos (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) :=
        continuous_of_dominated (bound := fun x => |h x|)
          (fun ξ => hc.aestronglyMeasurable.mul (by fun_prop))
          (fun ξ => Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
          hhint.abs (Filter.Eventually.of_forall fun x => by fun_prop)
      have hci : Continuous (fun ξ : ℝ × ℝ => ∫ x : ℝ × ℝ, h x * Real.sin (2 * Real.pi * (x.1 * ξ.1 + x.2 * ξ.2))) :=
        continuous_of_dominated (bound := fun x => |h x|)
          (fun ξ => hc.aestronglyMeasurable.mul (by fun_prop))
          (fun ξ => Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
          hhint.abs (Filter.Eventually.of_forall fun x => by fun_prop)
      exact (hcr.pow 2).add (hci.pow 2)
    have hterm_eq : ∀ r : ℝ,
        ∫ ξ : ℝ × ℝ, gEps2 ε ξ * Hsq ξ * besselJ0 (2 * Real.pi * r * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)) =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ) := by
      intro r
      have h0 : ∀ θ : ℝ,
          ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ) =
          ∫ ξ : ℝ × ℝ, gEps2 ε ξ * Hsq ξ *
            Real.cos (2 * Real.pi * (ξ.1 * (r * Real.cos θ) + ξ.2 * (r * Real.sin θ))) := fun θ =>
        (fourier_fubini_shift hε hc hsupp (r * Real.cos θ, r * Real.sin θ)).symm
      simp_rw [h0]
      have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ ξ : ℝ × ℝ, gEps2 ε ξ * Hsq ξ *
              Real.cos (2 * Real.pi * (ξ.1 * (r * Real.cos θ) + ξ.2 * (r * Real.sin θ))) =
          ∫ ξ : ℝ × ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              gEps2 ε ξ * Hsq ξ *
              Real.cos (2 * Real.pi * (ξ.1 * (r * Real.cos θ) + ξ.2 * (r * Real.sin θ))) := by
        have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
        simp_rw [intervalIntegral.integral_of_le h2pi]
        have hbi : Integrable (fun p : ℝ × (ℝ × ℝ) => gEps2 ε p.2 * Hsq p.2 *
            Real.cos (2 * Real.pi * (p.2.1 * (r * Real.cos p.1) + p.2.2 * (r * Real.sin p.1))))
            ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod volume) := by
          have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) =>
              (1 : ℝ) * (gEps2 ε p.2 * (2 * (∫ x : ℝ × ℝ, |h x|) ^ 2)))
              ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod volume) :=
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mul_prod
              ((integrable_gEps2 hε).mul_const _)
          refine hdom.mono' ?_ ?_
          · exact (((integrable_gEps2 hε).aestronglyMeasurable.comp_snd).mul
              (hHsq_cont.comp continuous_snd).aestronglyMeasurable).mul (by fun_prop)
          · filter_upwards with ⟨θ, ξ⟩
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gEps2_pos ε ξ), abs_of_nonneg (hHsq_nn ξ), one_mul]
            exact le_trans (mul_le_of_le_one_right (mul_nonneg (gEps2_pos ε ξ).le (hHsq_nn ξ)) (Real.abs_cos_le_one _))
              (mul_le_mul_of_nonneg_left (hHsq_bd ξ) (gEps2_pos ε ξ).le)
        exact integral_integral_swap hbi
      rw [hswap, ← integral_const_mul]
      congr 1; ext ξ
      rw [intervalIntegral.integral_const_mul]
      have h1 := radial_cos_avg_eq_besselJ0 ξ r
      rw [← h1]; ring
    have h0_eq : ∫ ξ : ℝ × ℝ, gEps2 ε ξ * Hsq ξ = ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h z := by
      have h1 := fourier_fubini_shift hε hc hsupp (0, 0)
      simpa using h1
    have hpos_int : 0 ≤ ∫ ξ : ℝ × ℝ, gEps2 ε ξ * Hsq ξ * bochnerG (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)) :=
      integral_nonneg fun ξ => mul_nonneg (mul_nonneg (gEps2_pos ε ξ).le (hHsq_nn ξ))
        (bochnerG_nonneg _ (by positivity))
    have hint_base : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ) volume := by
      refine ((integrable_gEps2 hε).mul_const (2 * (∫ x : ℝ × ℝ, |h x|) ^ 2)).mono'
        ((integrable_gEps2 hε).aestronglyMeasurable.mul hHsq_cont.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gEps2_pos ε ξ), abs_of_nonneg (hHsq_nn ξ)]
      exact mul_le_mul_of_nonneg_left (hHsq_bd ξ) (gEps2_pos ε ξ).le
    have hint_j0 : ∀ r : ℝ, Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ * besselJ0 (2 * Real.pi * r * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))) volume := by
      intro r
      have hjb1 : ∀ x : ℝ, |besselJ0 x| ≤ 1 := fun x => by
        rw [← besselJ0Int_eq_besselJ0]; unfold besselJ0Int
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
        have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
        have h1 : |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)| ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
          le_trans (intervalIntegral.abs_integral_le_integral_abs h2pi)
            (intervalIntegral.integral_mono_on h2pi ((Continuous.abs (by fun_prop)).intervalIntegrable _ _)
              intervalIntegrable_const fun θ _ => Real.abs_cos_le_one _)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
        calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)|
            ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 := by field_simp [Real.pi_ne_zero]
      refine hint_base.mono' (hint_base.aestronglyMeasurable.mul
          (continuous_besselJ0.comp (by fun_prop)).aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (gEps2_pos ε ξ).le (hHsq_nn ξ))]
      exact mul_le_of_le_one_right (mul_nonneg (gEps2_pos ε ξ).le (hHsq_nn ξ)) (hjb1 _)
    have hlist_int : ∀ (L : List ((Int × Int) × Int)),
        ∫ ξ : ℝ × ℝ, gEps2 ε ξ * Hsq ξ *
          (L.map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum =
        (L.map fun p => ((p.2 : ℝ) / (dRat : ℝ)) *
          ∫ ξ : ℝ × ℝ, gEps2 ε ξ * Hsq ξ * besselJ0 (2 * Real.pi * pqRadius p.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))).sum := by
      intro L; induction L with
      | nil => simp
      | cons p rest ih =>
          have h1 : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
              (((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))))) volume := by
            have heq : (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
                (((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))))) =
                fun ξ => ((p.2 : ℝ) / (dRat : ℝ)) * (gEps2 ε ξ * Hsq ξ * besselJ0 (2 * Real.pi * pqRadius p.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))) := by
              ext ξ
              rw [show pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)) =
                2 * Real.pi * pqRadius p.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) by ring]
              ring
            rw [heq]; exact (hint_j0 (pqRadius p.1)).const_mul _
          have h2 : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
              (rest.map fun q => ((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum) volume := by
            clear ih h1; induction rest with
            | nil => simp
            | cons q qr ihr =>
                have hq : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
                    (((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))))) volume := by
                  have heq : (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
                      (((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))))) =
                      fun ξ => ((q.2 : ℝ) / (dRat : ℝ)) * (gEps2 ε ξ * Hsq ξ * besselJ0 (2 * Real.pi * pqRadius q.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))) := by
                    ext ξ
                    rw [show pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)) =
                      2 * Real.pi * pqRadius q.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) by ring]
                    ring
                  rw [heq]; exact (hint_j0 (pqRadius q.1)).const_mul _
                have hsplit : (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
                    (((q :: qr).map fun r => ((r.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius r.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum)) =
                    fun ξ => gEps2 ε ξ * Hsq ξ * (((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))) +
                      gEps2 ε ξ * Hsq ξ * ((qr.map fun r => ((r.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius r.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum) := by
                  ext ξ; simp only [List.map_cons, List.sum_cons, mul_add]
                rw [hsplit]; exact hq.add ihr
          have hsplit : (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
              (((p :: rest).map fun q => ((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum)) =
              fun ξ => gEps2 ε ξ * Hsq ξ * (((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))) +
                gEps2 ε ξ * Hsq ξ * ((rest.map fun q => ((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum) := by
            ext ξ; simp only [List.map_cons, List.sum_cons, mul_add]
          rw [hsplit, integral_add h1 h2, ih]
          simp only [List.map_cons, List.sum_cons]
          congr 1
          have heq : (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
              (((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))))) =
              fun ξ => ((p.2 : ℝ) / (dRat : ℝ)) * (gEps2 ε ξ * Hsq ξ * besselJ0 (2 * Real.pi * pqRadius p.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))) := by
            ext ξ
            rw [show pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)) =
              2 * Real.pi * pqRadius p.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) by ring]
            ring
          rw [heq, integral_const_mul]
    have hboch_exp : (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ * bochnerG (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))) =
        fun ξ => ((c0Int : ℝ) / (dRat : ℝ)) * (gEps2 ε ξ * Hsq ξ) +
          gEps2 ε ξ * Hsq ξ * ((List.zip pairClassesPQ cInInt).map fun p =>
            ((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum := by
      ext ξ; unfold bochnerG; rw [list_zipWith_eq_zip_map]; ring
    rw [hboch_exp] at hpos_int
    have hint_tail : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ * ((List.zip pairClassesPQ cInInt).map fun p =>
        ((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum) volume := by
      have : ∀ L : List ((Int × Int) × Int), Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
          (L.map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum) volume := by
        intro L; induction L with
        | nil => simp
        | cons q qr ihr =>
            have hq : Integrable (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
                (((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))))) volume := by
              have heq : (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
                  (((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))))) =
                  fun ξ => ((q.2 : ℝ) / (dRat : ℝ)) * (gEps2 ε ξ * Hsq ξ * besselJ0 (2 * Real.pi * pqRadius q.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2))) := by
                ext ξ
                rw [show pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)) =
                  2 * Real.pi * pqRadius q.1 * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) by ring]
                ring
              rw [heq]; exact (hint_j0 (pqRadius q.1)).const_mul _
            have hsplit : (fun ξ : ℝ × ℝ => gEps2 ε ξ * Hsq ξ *
                (((q :: qr).map fun r => ((r.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius r.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum)) =
                fun ξ => gEps2 ε ξ * Hsq ξ * (((q.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius q.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))) +
                  gEps2 ε ξ * Hsq ξ * ((qr.map fun r => ((r.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius r.1 * (2 * Real.pi * Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)))).sum) := by
              ext ξ; simp only [List.map_cons, List.sum_cons, mul_add]
            rw [hsplit]; exact hq.add ihr
      exact this _
    rw [integral_add (hint_base.const_mul _) hint_tail, integral_const_mul, h0_eq, hlist_int] at hpos_int
    rw [list_zipWith_eq_zip_map]
    simpa [hterm_eq] using hpos_int
  have ht0 : Tendsto (fun ε : ℝ => ((c0Int : ℝ) / (dRat : ℝ)) * (∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h z))
      (𝓝[>] 0) (𝓝 (((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 h (0, 0))) := by
    have h1 := tendsto_wEps2_conv hΦcont hΦbd (0, 0)
    simpa using h1.const_mul ((c0Int : ℝ) / (dRat : ℝ))
  have ht_rad : ∀ r : ℝ,
      Tendsto (fun ε : ℝ => (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ))
      (𝓝[>] 0) (𝓝 (radAutocorr2 h r)) := by
    intro r
    unfold radAutocorr2
    refine Tendsto.const_mul (1 / (2 * Real.pi)) ?_
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [intervalIntegral.integral_of_le h2pi]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => MΦ) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hct : Continuous (fun θ : ℝ => ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ)) :=
        continuous_of_dominated (bound := fun z => wEps2 ε z * MΦ)
          (fun θ => (integrable_wEps2 hε).aestronglyMeasurable.mul (hΦcont.comp (by fun_prop)).aestronglyMeasurable)
          (fun θ => Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wEps2_pos hε z)]
            exact mul_le_mul_of_nonneg_left (hΦbd _) (wEps2_pos hε z).le)
          ((integrable_wEps2 hε).mul_const MΦ)
          (Filter.Eventually.of_forall fun z => continuous_const.mul (hΦcont.comp (by fun_prop)))
      exact hct.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hw2c : Continuous (wEps2 ε) := by unfold wEps2 wEps1; fun_prop
      filter_upwards with θ
      rw [Real.norm_eq_abs]
      calc |∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ)|
          ≤ ∫ z : ℝ × ℝ, |wEps2 ε z * autocorr2 h (z.1 + r * Real.cos θ, z.2 + r * Real.sin θ)| := abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ × ℝ, wEps2 ε z * MΦ := by
            refine integral_mono ?_ ((integrable_wEps2 hε).mul_const MΦ) fun z => ?_
            · refine ((integrable_wEps2 hε).mul_const MΦ).mono'
                ((hw2c.mul (hΦcont.comp (by fun_prop))).abs.aestronglyMeasurable) ?_
              filter_upwards with z; rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (wEps2_pos hε z)]
              exact mul_le_mul_of_nonneg_left (hΦbd _) (wEps2_pos hε z).le
            · rw [abs_mul, abs_of_pos (wEps2_pos hε z)]; exact mul_le_mul_of_nonneg_left (hΦbd _) (wEps2_pos hε z).le
        _ = MΦ := by rw [integral_mul_const, integral_wEps2 hε, one_mul]
    · filter_upwards with θ
      exact tendsto_wEps2_conv hΦcont hΦbd (r * Real.cos θ, r * Real.sin θ)
  have ht_list : ∀ L : List ((Int × Int) × Int),
      Tendsto (fun ε : ℝ => (L.map fun p => ((p.2 : ℝ) / (dRat : ℝ)) *
        ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ z : ℝ × ℝ, wEps2 ε z * autocorr2 h (z.1 + pqRadius p.1 * Real.cos θ, z.2 + pqRadius p.1 * Real.sin θ))).sum)
      (𝓝[>] 0) (𝓝 ((L.map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius p.1)).sum)) := by
    intro L; induction L with
    | nil => exact tendsto_const_nhds
    | cons p rest ih =>
        simpa [List.map_cons, List.sum_cons] using ((ht_rad (pqRadius p.1)).const_mul ((p.2 : ℝ) / (dRat : ℝ))).add ih
  have ht_all := ht0.add (ht_list (List.zip pairClassesPQ cInInt))
  rw [list_zipWith_eq_zip_map]
  refine ge_of_tendsto ht_all ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h1 := hreg_nonneg ε hε
  rw [list_zipWith_eq_zip_map] at h1
  exact h1

end C100a
