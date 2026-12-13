module

public import C100a.BochnerPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open MeasureTheory Real Filter Topology Set

lemma isAddRightInvariant_volume_prod2 : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance

lemma integral_shift_prod2 (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) :
    ∫ y : ℝ × ℝ, f (y.1 + v.1, y.2 + v.2) = ∫ y : ℝ × ℝ, f y := by
  have := isAddRightInvariant_volume_prod2
  have h : (fun y : ℝ × ℝ => f (y.1 + v.1, y.2 + v.2)) = fun y => f (y + v) := rfl
  rw [h, integral_add_right_eq_self]

lemma integrable_sq_of_memLp2 {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun y : ℝ × ℝ => (f y) ^ 2) volume := by
  simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hf.integrable_norm_rpow (by norm_num) (by norm_num)

lemma integral_sq_le_of_eLpNorm_le {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 volume) {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : eLpNorm f 2 volume ≤ ENNReal.ofReal δ) :
    ∫ y : ℝ × ℝ, (f y) ^ 2 ≤ δ ^ 2 := by
  have h1 := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h2to : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2to] at h1
  have hI_nn : 0 ≤ ∫ y : ℝ × ℝ, (f y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnorm_eq : (fun y : ℝ × ℝ => ‖f y‖ ^ (2 : ℝ)) = fun y => (f y) ^ 2 := by
    ext y; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hnorm_eq] at h1
  rw [h1] at hle
  have hrpow_le : (∫ y : ℝ × ℝ, (f y) ^ 2) ^ (2 : ℝ)⁻¹ ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ).mp hle
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hI_nn _) hrpow_le 2
  have hback : ((∫ y : ℝ × ℝ, (f y) ^ 2) ^ (2 : ℝ)⁻¹) ^ 2 = ∫ y : ℝ × ℝ, (f y) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI_nn]; norm_num
  rwa [hback] at hsq

lemma integrable_shift_mul_of_memLp2 {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (v : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => f (y.1 + v.1, y.2 + v.2) * g y) volume := by
  have := isAddRightInvariant_volume_prod2
  have hshift : Integrable (fun y : ℝ × ℝ => (f (y.1 + v.1, y.2 + v.2)) ^ 2) volume :=
    (integrable_sq_of_memLp2 hf).comp_add_right v
  have hdom := (hshift.add (integrable_sq_of_memLp2 hg)).div_const 2
  have hf_meas : AEStronglyMeasurable (fun y : ℝ × ℝ => f (y.1 + v.1, y.2 + v.2)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (measurePreserving_add_right volume v).quasiMeasurePreserving
  refine hdom.mono' (hf_meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  have h1 : |f (y.1 + v.1, y.2 + v.2) * g y| ≤ ((f (y.1 + v.1, y.2 + v.2)) ^ 2 + (g y) ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f (y.1 + v.1, y.2 + v.2) - g y),
      sq_nonneg (f (y.1 + v.1, y.2 + v.2) + g y)]
  exact h1

lemma abs_integral_shift_mul_le {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {δ : ℝ} (hδ : 0 < δ)
    (hf_le : ∫ y : ℝ × ℝ, (f y) ^ 2 ≤ δ ^ 2) (v : ℝ × ℝ) :
    |∫ y : ℝ × ℝ, f (y.1 + v.1, y.2 + v.2) * g y| ≤ (δ / 2) * (1 + ∫ y : ℝ × ℝ, (g y) ^ 2) := by
  have := isAddRightInvariant_volume_prod2
  have hshift_sq : Integrable (fun y : ℝ × ℝ => (f (y.1 + v.1, y.2 + v.2)) ^ 2) volume :=
    (integrable_sq_of_memLp2 hf).comp_add_right v
  have hg_sq := integrable_sq_of_memLp2 hg
  have hdom : Integrable (fun y : ℝ × ℝ => (1 / (2 * δ)) * (f (y.1 + v.1, y.2 + v.2)) ^ 2 + (δ / 2) * (g y) ^ 2) volume :=
    (hshift_sq.const_mul _).add (hg_sq.const_mul _)
  have hpt : ∀ y : ℝ × ℝ, |f (y.1 + v.1, y.2 + v.2) * g y| ≤
      (1 / (2 * δ)) * (f (y.1 + v.1, y.2 + v.2)) ^ 2 + (δ / 2) * (g y) ^ 2 := by
    intro y
    rw [abs_le]
    have h1 := sq_nonneg (f (y.1 + v.1, y.2 + v.2) - δ * g y)
    have h2 := sq_nonneg (f (y.1 + v.1, y.2 + v.2) + δ * g y)
    have h2δ : 0 < 2 * δ := by linarith
    constructor <;> [skip; skip] <;> field_simp [hδ.ne'] <;> nlinarith
  calc |∫ y : ℝ × ℝ, f (y.1 + v.1, y.2 + v.2) * g y|
      ≤ ∫ y : ℝ × ℝ, |f (y.1 + v.1, y.2 + v.2) * g y| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ × ℝ, ((1 / (2 * δ)) * (f (y.1 + v.1, y.2 + v.2)) ^ 2 + (δ / 2) * (g y) ^ 2) :=
        integral_mono (integrable_shift_mul_of_memLp2 hf hg v).abs hdom hpt
    _ = (1 / (2 * δ)) * (∫ y : ℝ × ℝ, (f (y.1 + v.1, y.2 + v.2)) ^ 2) + (δ / 2) * (∫ y : ℝ × ℝ, (g y) ^ 2) := by
        rw [integral_add (hshift_sq.const_mul _) (hg_sq.const_mul _), integral_const_mul, integral_const_mul]
    _ = (1 / (2 * δ)) * (∫ y : ℝ × ℝ, (f y) ^ 2) + (δ / 2) * (∫ y : ℝ × ℝ, (g y) ^ 2) := by
        rw [integral_shift_prod2 (fun y => (f y) ^ 2) v]
    _ ≤ (1 / (2 * δ)) * δ ^ 2 + (δ / 2) * (∫ y : ℝ × ℝ, (g y) ^ 2) := by
        have hpos : 0 ≤ 1 / (2 * δ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hf_le hpos]
    _ = (δ / 2) * (1 + ∫ y : ℝ × ℝ, (g y) ^ 2) := by field_simp [hδ.ne']

lemma abs_autocorr2_sub_le {h φ : ℝ × ℝ → ℝ}
    (hh : MemLp h 2 volume) (hφ : MemLp φ 2 volume) {δ : ℝ} (hδ : 0 < δ)
    (hdiff : eLpNorm (h - φ) 2 volume ≤ ENNReal.ofReal δ) (v : ℝ × ℝ) :
    |autocorr2 h v - autocorr2 φ v| ≤
      (δ / 2) * (2 + (∫ y : ℝ × ℝ, (h y) ^ 2) + (∫ y : ℝ × ℝ, (φ y) ^ 2)) := by
  have hd_lp : MemLp (h - φ) 2 volume := hh.sub hφ
  have hd_sq : ∫ y : ℝ × ℝ, ((h - φ) y) ^ 2 ≤ δ ^ 2 := integral_sq_le_of_eLpNorm_le hd_lp hδ.le hdiff
  have h1 := integrable_shift_mul_of_memLp2 hh hh v
  have h2 := integrable_shift_mul_of_memLp2 hφ hφ v
  have h3 := integrable_shift_mul_of_memLp2 hd_lp hh v
  have h4 := integrable_shift_mul_of_memLp2 hφ hd_lp v
  have hdecomp : autocorr2 h v - autocorr2 φ v =
      (∫ y : ℝ × ℝ, (h - φ) (y.1 + v.1, y.2 + v.2) * h y) +
      (∫ y : ℝ × ℝ, φ (y.1 + v.1, y.2 + v.2) * (h - φ) y) := by
    unfold autocorr2
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    congr 1; ext y; simp only [Pi.sub_apply]; ring
  have hb1 := abs_integral_shift_mul_le hd_lp hh hδ hd_sq v
  have hb2_sym : ∫ y : ℝ × ℝ, φ (y.1 + v.1, y.2 + v.2) * (h - φ) y =
      ∫ y : ℝ × ℝ, (h - φ) (y.1 + (-v.1), y.2 + (-v.2)) * φ y := by
    have hshift := integral_shift_prod2 (fun y => (h - φ) (y.1 + (-v.1), y.2 + (-v.2)) * φ y) v
    rw [← hshift]
    congr 1; ext y; simp only [add_neg_cancel_right]; ring
  have hb2 : |∫ y : ℝ × ℝ, φ (y.1 + v.1, y.2 + v.2) * (h - φ) y| ≤
      (δ / 2) * (1 + ∫ y : ℝ × ℝ, (φ y) ^ 2) := by
    rw [hb2_sym]; exact abs_integral_shift_mul_le hd_lp hφ hδ hd_sq (-v.1, -v.2)
  rw [hdecomp]
  calc |(∫ y, (h - φ) (y.1 + v.1, y.2 + v.2) * h y) + (∫ y, φ (y.1 + v.1, y.2 + v.2) * (h - φ) y)|
      ≤ |∫ y, (h - φ) (y.1 + v.1, y.2 + v.2) * h y| + |∫ y, φ (y.1 + v.1, y.2 + v.2) * (h - φ) y| := abs_add_le _ _
    _ ≤ (δ / 2) * (1 + (∫ y, (h y) ^ 2)) + (δ / 2) * (1 + (∫ y, (φ y) ^ 2)) := add_le_add hb1 hb2
    _ = (δ / 2) * (2 + (∫ y, (h y) ^ 2) + (∫ y, (φ y) ^ 2)) := by ring

lemma integral_sq_approx_le {h φ : ℝ × ℝ → ℝ}
    (hh : MemLp h 2 volume) (hφ : MemLp φ 2 volume) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : eLpNorm (h - φ) 2 volume ≤ ENNReal.ofReal δ) :
    ∫ y : ℝ × ℝ, (φ y) ^ 2 ≤ 2 * (∫ y : ℝ × ℝ, (h y) ^ 2) + 2 * δ ^ 2 := by
  have hd_sq := integral_sq_le_of_eLpNorm_le (hh.sub hφ) hδ hdiff
  have hpt : ∀ y : ℝ × ℝ, (φ y) ^ 2 ≤ 2 * (h y) ^ 2 + 2 * ((h - φ) y) ^ 2 := fun y => by
    simp only [Pi.sub_apply]; nlinarith [sq_nonneg (2 * h y - φ y)]
  calc ∫ y : ℝ × ℝ, (φ y) ^ 2
      ≤ ∫ y : ℝ × ℝ, (2 * (h y) ^ 2 + 2 * ((h - φ) y) ^ 2) :=
        integral_mono (integrable_sq_of_memLp2 hφ)
          (((integrable_sq_of_memLp2 hh).const_mul 2).add ((integrable_sq_of_memLp2 (hh.sub hφ)).const_mul 2)) hpt
    _ = 2 * (∫ y : ℝ × ℝ, (h y) ^ 2) + 2 * (∫ y : ℝ × ℝ, ((h - φ) y) ^ 2) := by
        rw [integral_add ((integrable_sq_of_memLp2 hh).const_mul 2) ((integrable_sq_of_memLp2 (hh.sub hφ)).const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ y : ℝ × ℝ, (h y) ^ 2) + 2 * δ ^ 2 := by linarith

lemma continuous_autocorr2_of_memLp2 {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 volume) :
    Continuous (autocorr2 h) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M := 2 + 3 * (∫ y : ℝ × ℝ, (h y) ^ 2) + 2
  have hM : 0 < M := by
    have : 0 ≤ ∫ y : ℝ × ℝ, (h y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    dsimp only [M]; linarith
  set δ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : (δ / 2) * M ≤ ε / 3 := by
    have h1 : δ ≤ ε / (3 * M) := min_le_right _ _
    have h2 : δ * M ≤ ε / 3 := by
      calc δ * M ≤ (ε / (3 * M)) * M := mul_le_mul_of_nonneg_right h1 hM.le
        _ = ε / 3 := by field_simp [hM.ne']
    linarith
  obtain ⟨φ, hφsupp, hφdiff, hφcont, hφlp⟩ :=
    hh.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'
  have hφ_sq := integral_sq_approx_le hh hφlp hδ.le hφdiff
  have hunif : ∀ v : ℝ × ℝ, |autocorr2 h v - autocorr2 φ v| ≤ ε / 3 := fun v => by
    have h1 := abs_autocorr2_sub_le hh hφlp hδ hφdiff v
    have h2 : 2 + (∫ y, (h y) ^ 2) + (∫ y, (φ y) ^ 2) ≤ M := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      dsimp only [M]; linarith
    have h3 : (δ / 2) * (2 + (∫ y, (h y) ^ 2) + (∫ y, (φ y) ^ 2)) ≤ (δ / 2) * M :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hcontφ := (continuous_and_bounded_autocorr2 hφcont hφsupp).1
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp (hcontφ.continuousAt (x := v₀)) (ε / 3) (by linarith)
  refine ⟨η, hη, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have h1 := hunif v
  have h2 := hunif v₀
  have h3 : |autocorr2 φ v - autocorr2 φ v₀| < ε / 3 := by simpa [Real.dist_eq] using hη_ball hv
  have htri : |autocorr2 h v - autocorr2 h v₀| ≤
      |autocorr2 h v - autocorr2 φ v| + |autocorr2 φ v - autocorr2 φ v₀| + |autocorr2 h v₀ - autocorr2 φ v₀| := by
    have ha := abs_add_le (autocorr2 h v - autocorr2 φ v) (autocorr2 φ v - autocorr2 φ v₀)
    have hb := abs_add_le ((autocorr2 h v - autocorr2 φ v) + (autocorr2 φ v - autocorr2 φ v₀)) (autocorr2 φ v₀ - autocorr2 h v₀)
    have hrew : ((autocorr2 h v - autocorr2 φ v) + (autocorr2 φ v - autocorr2 φ v₀)) + (autocorr2 φ v₀ - autocorr2 h v₀) =
        autocorr2 h v - autocorr2 h v₀ := by ring
    rw [hrew, abs_sub_comm (autocorr2 φ v₀)] at hb; linarith
  linarith

theorem bochner_autocorr_nonneg_l2 {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 volume) :
    0 ≤ ((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 h (0, 0) +
      (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq)) pairClassesPQ cInInt).sum := by
  by_contra hlt
  push Not at hlt
  set S_h := ((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 h (0, 0) +
      (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq)) pairClassesPQ cInInt).sum
  have hneg : 0 < -S_h := by linarith
  set W : ℝ := |(c0Int : ℝ) / (dRat : ℝ)| +
      (cInInt.map fun (c : Int) => |(c : ℝ) / (dRat : ℝ)|).sum + 1
  have hW : 0 < W := by
    have hsum_nn : 0 ≤ (cInInt.map fun (c : Int) => |(c : ℝ) / (dRat : ℝ)|).sum :=
      List.sum_nonneg (fun x hx => by rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact abs_nonneg _)
    dsimp only [W]; linarith [abs_nonneg ((c0Int : ℝ) / (dRat : ℝ))]
  set M := 2 + 3 * (∫ y : ℝ × ℝ, (h y) ^ 2) + 2
  have hM : 0 < M := by
    have : 0 ≤ ∫ y : ℝ × ℝ, (h y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    dsimp only [M]; linarith
  set δ := min 1 ((-S_h) / (2 * W * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hneg (by positivity))
  obtain ⟨φ, hφsupp, hφdiff, hφcont, hφlp⟩ :=
    hh.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'
  have hφ_sq := integral_sq_approx_le hh hφlp hδ.le hφdiff
  set B := (δ / 2) * M
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hunif : ∀ v : ℝ × ℝ, |autocorr2 h v - autocorr2 φ v| ≤ B := fun v => by
    have h1 := abs_autocorr2_sub_le hh hφlp hδ hφdiff v
    have hδ2 : δ ^ 2 ≤ 1 := by have : δ ≤ 1 := min_le_left _ _; nlinarith
    have h2 : 2 + (∫ y, (h y) ^ 2) + (∫ y, (φ y) ^ 2) ≤ M := by dsimp only [M]; linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hcont_h := continuous_autocorr2_of_memLp2 hh
  have hcont_φ := (continuous_and_bounded_autocorr2 hφcont hφsupp).1
  have hrad_diff : ∀ r : ℝ, |radAutocorr2 h r - radAutocorr2 φ r| ≤ B := fun r => by
    unfold radAutocorr2
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hint_h : IntervalIntegrable (fun θ => autocorr2 h (r * Real.cos θ, r * Real.sin θ)) volume 0 (2 * Real.pi) :=
      (hcont_h.comp (by fun_prop)).intervalIntegrable _ _
    have hint_φ : IntervalIntegrable (fun θ => autocorr2 φ (r * Real.cos θ, r * Real.sin θ)) volume 0 (2 * Real.pi) :=
      (hcont_φ.comp (by fun_prop)).intervalIntegrable _ _
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_h hint_φ, abs_mul, abs_of_pos (one_div_pos.mpr h2pi)]
    have hle := intervalIntegral.abs_integral_le_integral_abs
      (f := fun θ => autocorr2 h (r * Real.cos θ, r * Real.sin θ) - autocorr2 φ (r * Real.cos θ, r * Real.sin θ))
      (μ := volume) h2pi.le
    have hbd : ∫ θ in (0 : ℝ)..(2 * Real.pi), |autocorr2 h (r * Real.cos θ, r * Real.sin θ) - autocorr2 φ (r * Real.cos θ, r * Real.sin θ)| ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), B :=
      intervalIntegral.integral_mono_on h2pi.le (hint_h.sub hint_φ).abs intervalIntegrable_const (fun θ _ => hunif _)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hbd
    have hfin : (1 / (2 * Real.pi)) * ((2 * Real.pi) * B) = B := by field_simp [h2pi.ne']
    calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), (autocorr2 h (r * Real.cos θ, r * Real.sin θ) - autocorr2 φ (r * Real.cos θ, r * Real.sin θ))|
        ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * B) :=
          mul_le_mul_of_nonneg_left (le_trans hle hbd) (one_div_pos.mpr h2pi).le
      _ = B := hfin
  have hlist_diff : ∀ (pqs : List (Int × Int)) (cs : List Int),
      |(List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq)) pqs cs).sum -
       (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 φ (pqRadius pq)) pqs cs).sum| ≤
      (cs.map fun (c : Int) => |(c : ℝ) / (dRat : ℝ)|).sum * B := by
    intro pqs
    induction pqs with
    | nil =>
        intro cs; simp only [List.zipWith_nil_left, List.sum_nil, sub_self, abs_zero]
        exact mul_nonneg (List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact abs_nonneg _) hB_nn
    | cons pq pr ih =>
        intro cs; cases cs with
        | nil => simp
        | cons c cr =>
            simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, add_mul]
            have hstep : |((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq) -
                ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 φ (pqRadius pq)| ≤ |(c : ℝ) / (dRat : ℝ)| * B := by
              rw [← mul_sub, abs_mul]
              exact mul_le_mul_of_nonneg_left (hrad_diff _) (abs_nonneg _)
            have hrew : (((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq) +
                (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq)) pr cr).sum) -
                (((c : ℝ) / (dRat : ℝ)) * radAutocorr2 φ (pqRadius pq) +
                (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 φ (pqRadius pq)) pr cr).sum) =
                (((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq) - ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 φ (pqRadius pq)) +
                ((List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq)) pr cr).sum -
                 (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 φ (pqRadius pq)) pr cr).sum) := by ring
            rw [hrew]; exact le_trans (abs_add_le _ _) (add_le_add hstep (ih cr))
  have hS_pos := bochner_autocorr_nonneg_of_continuous hφcont hφsupp
  set S_φ := ((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 φ (0, 0) +
      (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 φ (pqRadius pq)) pairClassesPQ cInInt).sum
  have h0_diff : |((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 h (0, 0) - ((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 φ (0, 0)| ≤
      |(c0Int : ℝ) / (dRat : ℝ)| * B := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hunif (0, 0)) (abs_nonneg _)
  have hS_diff : |S_h - S_φ| ≤ W * B := by
    have hrew : S_h - S_φ =
        (((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 h (0, 0) - ((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 φ (0, 0)) +
        ((List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq)) pairClassesPQ cInInt).sum -
         (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 φ (pqRadius pq)) pairClassesPQ cInInt).sum) := by
      dsimp only [S_h, S_φ]; ring
    rw [hrew]
    have h1 := le_trans (abs_add_le _ _) (add_le_add h0_diff (hlist_diff pairClassesPQ cInInt))
    dsimp only [W]; nlinarith [hB_nn]
  have hWB : W * B ≤ (-S_h) / 4 := by
    have hδ_le : δ ≤ (-S_h) / (2 * W * M) := min_le_right _ _
    have h1 : W * B = (W * M / 2) * δ := by dsimp only [B]; ring
    rw [h1]
    calc (W * M / 2) * δ ≤ (W * M / 2) * ((-S_h) / (2 * W * M)) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = (-S_h) / 4 := by field_simp [hW.ne', hM.ne']; ring
  have hge := (abs_le.mp hS_diff).1
  linarith

end C100a
