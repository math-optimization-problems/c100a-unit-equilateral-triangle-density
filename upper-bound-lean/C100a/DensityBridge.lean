module

public import C100a.Defs
public import C100a.CombAvg
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open MeasureTheory Real Filter Set

noncomputable def e2Equiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans MeasurableEquiv.finTwoArrow

lemma e2Equiv_apply (p : EuclideanSpace ℝ (Fin 2)) : e2Equiv p = (p 0, p 1) := rfl

lemma measurePreserving_e2Equiv : MeasurePreserving e2Equiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

lemma dist_sq_eq_sqDist2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = sqDist2 (e2Equiv p) (e2Equiv q) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, e2Equiv_apply, e2Equiv_apply, sqDist2]
  simp [Real.dist_eq, sq_abs]

lemma volume_disk2_eq_pi_mul_sq (x₀ : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (disk2 x₀ R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  set p₀ := e2Equiv.symm x₀
  have hpre : e2Equiv ⁻¹' disk2 x₀ R = Metric.ball p₀ R := by
    ext p; simp only [mem_preimage, disk2, mem_ofPred_eq, Metric.mem_ball]
    have hx : e2Equiv p₀ = x₀ := e2Equiv.apply_symm_apply x₀
    rw [← hx, ← dist_sq_eq_sqDist2]
    constructor
    · intro h; nlinarith [dist_nonneg (x := p) (y := p₀)]
    · intro h; exact pow_lt_pow_left₀ h dist_nonneg (by norm_num)
  have hmp := measurePreserving_e2Equiv.measure_preimage (measurableSet_disk2 x₀ R).nullMeasurableSet
  rw [hpre] at hmp
  rw [← hmp, EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard]
  have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = 2 := by norm_num
    rw [this, show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  simp only [Nat.cast_ofNat, hgam, div_one, hsq]
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]

lemma volume_disk2_toReal (x₀ : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (volume (disk2 x₀ R)).toReal = Real.pi * R ^ 2 := by
  rw [volume_disk2_eq_pi_mul_sq x₀ hR, ENNReal.toReal_ofReal (by positivity)]

lemma pqRadius_le_four (pq : Int × Int) (hpq : pq ∈ pairClassesPQ) :
    0 ≤ pqRadius pq ∧ pqRadius pq ≤ 4 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hchk : pairClassesPQ.all (fun p => decide (p.1 + (if 0 ≤ p.2 then 6 * p.2 else 0) ≤ 16 * (radDen : Int))) = true := by decide +kernel
  have h1 := of_decide_eq_true ((List.all_eq_true.mp hchk) pq hpq)
  have hs33 : Real.sqrt 33 ≤ 6 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hcast : (pq.1 : ℝ) + (pq.2 : ℝ) * Real.sqrt 33 ≤ 16 * (radDen : ℝ) := by
    by_cases h2 : 0 ≤ pq.2
    · rw [ite_eq_left h2] at h1
      have h1R : (pq.1 : ℝ) + 6 * (pq.2 : ℝ) ≤ 16 * (radDen : ℝ) := by exact_mod_cast h1
      have h2R : (0 : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast h2
      linarith only [h1R, mul_le_mul_of_nonneg_left hs33 h2R]
    · rw [ite_eq_right h2, add_zero] at h1
      have h1R : (pq.1 : ℝ) ≤ 16 * (radDen : ℝ) := by exact_mod_cast h1
      have h2R : (pq.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h2)
      linarith only [h1R, mul_nonpos_of_nonpos_of_nonneg h2R (Real.sqrt_nonneg 33)]
  have hrd : (0 : ℝ) < (radDen : ℝ) := by unfold radDen; norm_num
  unfold pqRadius
  rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hrd]; linarith

lemma shift_disk_diff_le {x₀ v : ℝ × ℝ} {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hv : sqDist2 v (0, 0) ≤ r ^ 2) {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) :
    |∫ y : ℝ × ℝ, (ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2) - ind2 (disk2 x₀ R) y) * g y| ≤
      4 * Real.pi * r * R := by
  have hRpos : 0 < R := by linarith
  have hW_int : Integrable (ind2 (disk2 x₀ R)) volume :=
    (integrable_indicator_iff (measurableSet_disk2 x₀ R)).mpr
      (integrableOn_const (hs := (volume_disk2_lt_top x₀ hRpos.le).ne))
  have := isAddRightInvariant_volume_prod2
  have hWv_int : Integrable (fun y : ℝ × ℝ => ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2)) volume :=
    hW_int.comp_add_right v
  let ann : Set (ℝ × ℝ) := disk2 x₀ (R + r) \ disk2 x₀ (R - r)
  have hann_m : MeasurableSet ann := (measurableSet_disk2 x₀ (R + r)).diff (measurableSet_disk2 x₀ (R - r))
  have hsupp : ∀ y : ℝ × ℝ,
      |(ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2) - ind2 (disk2 x₀ R) y) * g y| ≤
      ann.indicator (fun _ => (1 : ℝ)) y := by
    intro y
    have htr : ∀ (a b : ℝ × ℝ), sqDist2 b (0, 0) ≤ r ^ 2 →
        (sqDist2 a x₀ < (R - r) ^ 2 → sqDist2 (a.1 + b.1, a.2 + b.2) x₀ < R ^ 2) ∧
        (sqDist2 (a.1 + b.1, a.2 + b.2) x₀ < R ^ 2 → sqDist2 a x₀ < (R + r) ^ 2) := by
      intro a b hb
      set dx := a.1 - x₀.1; set dy := a.2 - x₀.2
      have hbn : b.1 ^ 2 + b.2 ^ 2 ≤ r ^ 2 := by unfold sqDist2 at hb; simpa using hb
      constructor
      · intro ha
        have han : dx ^ 2 + dy ^ 2 < (R - r) ^ 2 := by unfold sqDist2 at ha; simpa [dx, dy] using ha
        have hcs : (dx * b.1 + dy * b.2) ^ 2 ≤ (dx ^ 2 + dy ^ 2) * (b.1 ^ 2 + b.2 ^ 2) := by
          nlinarith [sq_nonneg (dx * b.2 - dy * b.1)]
        have hprod : (dx ^ 2 + dy ^ 2) * (b.1 ^ 2 + b.2 ^ 2) ≤ ((R - r) * r) ^ 2 := by
          have := mul_le_mul han.le hbn (by positivity) (by positivity); linarith
        have hlin : dx * b.1 + dy * b.2 ≤ (R - r) * r := by
          by_contra hlt; push Not at hlt
          have hY : 0 ≤ (R - r) * r := mul_nonneg (by linarith) hr
          nlinarith [hcs, hprod]
        unfold sqDist2
        have hexp : (a.1 + b.1 - x₀.1) ^ 2 + (a.2 + b.2 - x₀.2) ^ 2 =
            (dx ^ 2 + dy ^ 2) + 2 * (dx * b.1 + dy * b.2) + (b.1 ^ 2 + b.2 ^ 2) := by dsimp [dx, dy]; ring
        rw [hexp]; nlinarith
      · intro hab
        set px := a.1 + b.1 - x₀.1; set py := a.2 + b.2 - x₀.2
        have hpn : px ^ 2 + py ^ 2 < R ^ 2 := by unfold sqDist2 at hab; simpa [px, py] using hab
        have hcs : (-px * b.1 - py * b.2) ^ 2 ≤ (px ^ 2 + py ^ 2) * (b.1 ^ 2 + b.2 ^ 2) := by
          nlinarith [sq_nonneg (px * b.2 - py * b.1)]
        have hprod : (px ^ 2 + py ^ 2) * (b.1 ^ 2 + b.2 ^ 2) ≤ (R * r) ^ 2 := by
          have := mul_le_mul hpn.le hbn (by positivity) (by positivity); linarith
        have hlin : -px * b.1 - py * b.2 ≤ R * r := by
          by_contra hlt; push Not at hlt
          have hY : 0 ≤ R * r := mul_nonneg hRpos.le hr
          nlinarith [hcs, hprod]
        unfold sqDist2
        have hexp : (a.1 - x₀.1) ^ 2 + (a.2 - x₀.2) ^ 2 =
            (px ^ 2 + py ^ 2) + 2 * (-px * b.1 - py * b.2) + (b.1 ^ 2 + b.2 ^ 2) := by dsimp [px, py]; ring
        rw [hexp]; nlinarith
    have h_inner_outer := htr y v hv
    by_cases hy_ann : y ∈ ann
    · rw [Set.indicator_of_mem hy_ann, abs_mul, abs_of_nonneg (hg0 y)]
      have hd1 : |ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2) - ind2 (disk2 x₀ R) y| ≤ 1 := by
        unfold ind2 Set.indicator; split_ifs <;> norm_num
      nlinarith [hg1 y, hg0 y]
    · rw [Set.indicator_of_notMem hy_ann]
      have heq0 : ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2) = ind2 (disk2 x₀ R) y := by
        by_cases h1 : y ∈ disk2 x₀ (R - r)
        · have h2 : y ∈ disk2 x₀ R := by
            simp only [disk2, mem_ofPred_eq] at h1 ⊢; nlinarith [show (R - r) ^ 2 ≤ R ^ 2 by nlinarith]
          have h3 : (y.1 + v.1, y.2 + v.2) ∈ disk2 x₀ R := h_inner_outer.1 h1
          unfold ind2; rw [Set.indicator_of_mem h3, Set.indicator_of_mem h2]
        · have h2 : y ∉ disk2 x₀ (R + r) := fun h => hy_ann ⟨h, h1⟩
          have h3 : y ∉ disk2 x₀ R := fun h => h2 (by simp only [disk2, mem_ofPred_eq] at h ⊢; nlinarith)
          have h4 : (y.1 + v.1, y.2 + v.2) ∉ disk2 x₀ R := fun h => h2 (h_inner_outer.2 h)
          unfold ind2; rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem h3]
      simp [heq0]
  have hann_int : Integrable (ann.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hann_m).mpr
      (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono sdiff_subset) (volume_disk2_lt_top x₀ (by linarith))).ne))
  have hint_lhs : Integrable (fun y : ℝ × ℝ => (ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2) - ind2 (disk2 x₀ R) y) * g y) volume := by
    refine hann_int.mono' (((hWv_int.aestronglyMeasurable.sub hW_int.aestronglyMeasurable)).mul hg_meas.aestronglyMeasurable) ?_
    filter_upwards with y; rw [Real.norm_eq_abs]; exact hsupp y
  have h1 : |∫ y : ℝ × ℝ, (ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2) - ind2 (disk2 x₀ R) y) * g y| ≤
      (volume ann).toReal := by
    calc |∫ y : ℝ × ℝ, (ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2) - ind2 (disk2 x₀ R) y) * g y|
        ≤ ∫ y : ℝ × ℝ, |(ind2 (disk2 x₀ R) (y.1 + v.1, y.2 + v.2) - ind2 (disk2 x₀ R) y) * g y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ × ℝ, ann.indicator (fun _ => (1 : ℝ)) y := integral_mono hint_lhs.abs hann_int hsupp
      _ = (volume ann).toReal := by
          rw [integral_indicator hann_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hsub_disk : disk2 x₀ (R - r) ⊆ disk2 x₀ (R + r) := fun y hy => by
    simp only [disk2, mem_ofPred_eq] at hy ⊢; nlinarith
  have hann_vol : (volume ann).toReal = 4 * Real.pi * r * R := by
    dsimp only [ann]
    rw [measure_sdiff hsub_disk (measurableSet_disk2 x₀ (R - r)).nullMeasurableSet
      (volume_disk2_lt_top x₀ (by linarith)).ne,
      ENNReal.toReal_sub_of_le (measure_mono hsub_disk) (volume_disk2_lt_top x₀ (by linarith)).ne,
      volume_disk2_toReal x₀ (by linarith), volume_disk2_toReal x₀ (by linarith)]
    ring
  linarith

theorem ballDensity_eventually_le (A : Set (EuclideanSpace ℝ (Fin 2)))
    (hAm : MeasurableSet A) (hAfree : AvoidsUnitEquilateralTriangle A) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ x : EuclideanSpace ℝ (Fin 2),
      ballDensity A x R ≤ (546519445 : ℝ) / (1000000000 : ℝ) := by
  have hacc := of_decide_eq_true comb_accounting_ok
  rcases hacc with ⟨hE_eq, hA_eq, hA_pos, hB_pos, hDeriv_pos, hSlack⟩
  set pU : ℝ := (boundNum : ℝ) / (boundDen : ℝ)
  have hU_eq : pU = (546519445 : ℝ) / (1000000000 : ℝ) := by
    dsimp only [pU]; unfold boundNum boundDen; norm_num
  have hD_pos : (0 : ℝ) < (dRat : ℝ) := by unfold dRat; norm_num
  have hA_R : (0 : ℝ) < (aInt : ℝ) := by exact_mod_cast hA_pos
  have hB_R : (0 : ℝ) < (bInt : ℝ) := by exact_mod_cast hB_pos
  have hE_R : (0 : ℝ) < (eInt : ℝ) := by unfold eInt; norm_num
  have hslack_pos : 0 < (aInt : ℝ) * pU ^ 2 + (eInt : ℝ) * pU - (bInt : ℝ) := by
    have hden : (0 : ℝ) < (boundDen : ℝ) := by unfold boundDen; norm_num
    have hsc : ((bInt * boundDen * boundDen : Int) : ℝ) <
        ((aInt * boundNum * boundNum + eInt * boundNum * boundDen : Int) : ℝ) := by exact_mod_cast hSlack
    push_cast at hsc
    dsimp only [pU]
    have h1 : (aInt : ℝ) * ((boundNum : ℝ) / (boundDen : ℝ)) ^ 2 + (eInt : ℝ) * ((boundNum : ℝ) / (boundDen : ℝ)) - (bInt : ℝ) =
        ((aInt : ℝ) * (boundNum : ℝ) ^ 2 + (eInt : ℝ) * (boundNum : ℝ) * (boundDen : ℝ) - (bInt : ℝ) * (boundDen : ℝ) ^ 2) / (boundDen : ℝ) ^ 2 := by
      field_simp [hden.ne']
    rw [h1]; exact div_pos (by linarith) (sq_pos_of_pos hden)
  set slack := (aInt : ℝ) * pU ^ 2 + (eInt : ℝ) * pU - (bInt : ℝ)
  set C_sum : ℝ := (cInInt.map fun (c : Int) => |(c : ℝ)|).sum
  have hCsum_nn : 0 ≤ C_sum := List.sum_nonneg fun z hz => by rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact abs_nonneg _
  set K_err : ℝ := 48 * C_sum + 15 * (bInt : ℝ) + 1
  have hK_pos : 0 < K_err := by dsimp only [K_err]; linarith
  refine ⟨max 10 (K_err / slack + 1), fun R hR x => ?_⟩
  have hR10 : 10 ≤ R := le_trans (le_max_left _ _) hR
  have hRpos : 0 < R := by linarith
  have hRK : K_err / R < slack := by
    have h1 : K_err / slack < R := by linarith [le_trans (le_max_right _ _) hR]
    rw [div_lt_iff₀ hRpos]
    have h2 : K_err < R * slack := (div_lt_iff₀ hslack_pos).mp h1
    linarith
  let S : Set (ℝ × ℝ) := e2Equiv '' A
  have hSm : MeasurableSet S := e2Equiv.measurableSet_image.mpr hAm
  have hSfree : AvoidsUnitTri2 S := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hpq hqr hpr
    rw [← dist_sq_eq_sqDist2] at hpq hqr hpr
    have hd1 : dist p q = 1 := by nlinarith only [hpq, dist_nonneg (x := p) (y := q)]
    have hd2 : dist q r = 1 := by nlinarith only [hqr, dist_nonneg (x := q) (y := r)]
    have hd3 : dist p r = 1 := by nlinarith only [hpr, dist_nonneg (x := p) (y := r)]
    exact hAfree p hp q hq r hr hd1 hd2 hd3
  set x₀ := e2Equiv x
  let W := disk2 x₀ R
  let S' := S ∩ W
  have hWm : MeasurableSet W := measurableSet_disk2 x₀ R
  have hS'm : MeasurableSet S' := hSm.inter hWm
  have hS'free : AvoidsUnitTri2 S' := fun p hp q hq r hr => hSfree p hp.1 q hq.1 r hr.1
  have hV_pos : 0 < (volume W).toReal := by
    dsimp only [W]; rw [volume_disk2_toReal x₀ hRpos.le]; positivity
  have hd_eq : ballDensity A x R = (volume S').toReal / (volume W).toReal := by
    unfold ballDensity
    have hball_pre : e2Equiv ⁻¹' W = Metric.ball x R := by
      ext p; simp only [mem_preimage, W, disk2, mem_ofPred_eq, Metric.mem_ball, x₀]
      rw [← dist_sq_eq_sqDist2]
      constructor
      · intro h; nlinarith only [h, dist_nonneg (x := p) (y := x), hRpos]
      · intro h; exact pow_lt_pow_left₀ h dist_nonneg (by norm_num)
    have hS'_pre : e2Equiv ⁻¹' S' = A ∩ Metric.ball x R := by
      rw [Set.preimage_inter, hball_pre, Set.preimage_image_eq _ e2Equiv.injective]
    have h1 := measurePreserving_e2Equiv.measure_preimage hWm.nullMeasurableSet
    have h2 := measurePreserving_e2Equiv.measure_preimage hS'm.nullMeasurableSet
    rw [hball_pre] at h1; rw [hS'_pre] at h2
    rw [← h1, ← h2]
  set d := ballDensity A x R
  have hd_nn : 0 ≤ d := by rw [hd_eq]; positivity
  have hd_le1 : d ≤ 1 := by
    rw [hd_eq, div_le_one hV_pos]
    exact ENNReal.toReal_mono (volume_disk2_lt_top x₀ hRpos.le).ne (measure_mono inter_subset_right)
  have hvol_S' : (volume S').toReal = d * (volume W).toReal := by
    rw [hd_eq]; field_simp [hV_pos.ne']
  let f := ind2 S'
  let w := ind2 W
  let h : ℝ × ℝ → ℝ := fun y => f y - d * w y
  have hf_lp : MemLp f 2 volume :=
    memLp_indicator_const 2 hS'm.nullMeasurableSet (1 : ℝ) (Or.inr (lt_of_le_of_lt (measure_mono inter_subset_right) (volume_disk2_lt_top x₀ hRpos.le)).ne)
  have hw_lp : MemLp w 2 volume :=
    memLp_indicator_const 2 hWm.nullMeasurableSet (1 : ℝ) (Or.inr (volume_disk2_lt_top x₀ hRpos.le).ne)
  have hh_lp : MemLp h 2 volume := hf_lp.sub (hw_lp.const_mul d)
  have hauto0 : autocorr2 h (0, 0) = (d - d ^ 2) * (volume W).toReal := by
    unfold autocorr2
    have hpt : (fun y : ℝ × ℝ => h (y.1 + 0, y.2 + 0) * h y) =
        fun y => (1 - 2 * d) * f y + d ^ 2 * w y := by
      ext y; dsimp only [h, f, w, ind2]; simp only [add_zero]
      by_cases hyW : y ∈ W
      · by_cases hyS : y ∈ S
        · have hyS' : y ∈ S' := ⟨hyS, hyW⟩
          rw [Set.indicator_of_mem hyS', Set.indicator_of_mem hyW]; ring
        · have hyS' : y ∉ S' := fun hc => hyS hc.1
          rw [Set.indicator_of_notMem hyS', Set.indicator_of_mem hyW]; ring
      · have hyS' : y ∉ S' := fun hc => hyW hc.2
        rw [Set.indicator_of_notMem hyS', Set.indicator_of_notMem hyW]; ring
    have hf_int : Integrable f volume :=
      (integrable_indicator_iff hS'm).mpr (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono inter_subset_right) (volume_disk2_lt_top x₀ hRpos.le)).ne))
    have hw_int : Integrable w volume :=
      (integrable_indicator_iff hWm).mpr (integrableOn_const (hs := (volume_disk2_lt_top x₀ hRpos.le).ne))
    rw [hpt, integral_add (hf_int.const_mul _) (hw_int.const_mul _), integral_const_mul, integral_const_mul]
    have hif : ∫ y, f y = (volume S').toReal := by
      unfold f ind2; rw [integral_indicator hS'm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hiw : ∫ y, w y = (volume W).toReal := by
      unfold w ind2; rw [integral_indicator hWm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hif, hiw, hvol_S']; ring
  have hrad_bd : ∀ pq ∈ pairClassesPQ,
      |radAutocorr2 h (pqRadius pq) - (radAutocorr2 f (pqRadius pq) - d ^ 2 * (volume W).toReal)| ≤
        (48 / R) * (volume W).toReal := by
    intro pq hpq
    obtain ⟨hr0, hr3⟩ := pqRadius_le_four pq hpq
    set r := pqRadius pq
    have hr0' : 0 ≤ r := hr0
    have hr3' : r ≤ 4 := hr3
    have hpt_v : ∀ v : ℝ × ℝ, sqDist2 v (0, 0) ≤ r ^ 2 →
        |autocorr2 h v - (autocorr2 f v - d ^ 2 * (volume W).toReal)| ≤ (48 / R) * (volume W).toReal := by
      intro v hv
      have hff := integrable_shift_mul_of_memLp2 hf_lp hf_lp v
      have hfw := integrable_shift_mul_of_memLp2 hf_lp hw_lp v
      have hwf := integrable_shift_mul_of_memLp2 hw_lp hf_lp v
      have hww := integrable_shift_mul_of_memLp2 hw_lp hw_lp v
      have hexp : autocorr2 h v - (autocorr2 f v - d ^ 2 * (volume W).toReal) =
          (-d) * (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * f y) +
          (-d) * (∫ y, (w (y.1 + (-v.1), y.2 + (-v.2)) - w y) * f y) +
          d ^ 2 * (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * w y) := by
        have h1 : autocorr2 h v =
            autocorr2 f v - d * (∫ y, f (y.1 + v.1, y.2 + v.2) * w y) -
            d * (∫ y, w (y.1 + v.1, y.2 + v.2) * f y) + d ^ 2 * autocorr2 w v := by
          unfold autocorr2; dsimp only [h]
          have hfn : (fun y : ℝ × ℝ => (f (y.1 + v.1, y.2 + v.2) - d * w (y.1 + v.1, y.2 + v.2)) * (f y - d * w y)) =
              fun y => ((f (y.1 + v.1, y.2 + v.2) * f y - d * (f (y.1 + v.1, y.2 + v.2) * w y)) -
                d * (w (y.1 + v.1, y.2 + v.2) * f y)) + d ^ 2 * (w (y.1 + v.1, y.2 + v.2) * w y) := by ext y; ring
          have ha : Integrable (fun y : ℝ × ℝ => f (y.1 + v.1, y.2 + v.2) * f y - d * (f (y.1 + v.1, y.2 + v.2) * w y)) volume :=
            hff.sub (hfw.const_mul d)
          have hb : Integrable (fun y : ℝ × ℝ => (f (y.1 + v.1, y.2 + v.2) * f y - d * (f (y.1 + v.1, y.2 + v.2) * w y)) -
              d * (w (y.1 + v.1, y.2 + v.2) * f y)) volume :=
            ha.sub (hwf.const_mul d)
          have hc : Integrable (fun y : ℝ × ℝ => d ^ 2 * (w (y.1 + v.1, y.2 + v.2) * w y)) volume :=
            hww.const_mul (d ^ 2)
          rw [hfn, integral_add hb hc, integral_sub ha (hwf.const_mul d),
            integral_sub hff (hfw.const_mul d), integral_const_mul, integral_const_mul, integral_const_mul]
        have hsym : (∫ y, f (y.1 + v.1, y.2 + v.2) * w y) = ∫ y, w (y.1 + (-v.1), y.2 + (-v.2)) * f y := by
          have hs := integral_shift_prod2 (fun y => w (y.1 + (-v.1), y.2 + (-v.2)) * f y) v
          rw [← hs]; congr 1; ext y; simp only [add_neg_cancel_right]; ring
        have hwf0 : ∫ y, w y * f y = d * (volume W).toReal := by
          have heq : (fun y => w y * f y) = f := by
            ext y; dsimp only [w, f, ind2]
            by_cases hy : y ∈ S'
            · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy.2, one_mul]
            · rw [Set.indicator_of_notMem hy, mul_zero]
          rw [heq]; unfold f ind2
          rw [integral_indicator hS'm, setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol_S']
        have hww0 : ∫ y, w y * w y = (volume W).toReal := by
          have heq : (fun y => w y * w y) = w := by
            ext y; dsimp only [w, ind2]; by_cases hy : y ∈ W <;> simp [hy]
          rw [heq]; unfold w ind2
          rw [integral_indicator hWm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        have hsub1 : (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * f y) =
            (∫ y, w (y.1 + v.1, y.2 + v.2) * f y) - d * (volume W).toReal := by
          have hwf_0 := integrable_shift_mul_of_memLp2 hw_lp hf_lp (0, 0)
          simp only [add_zero] at hwf_0
          have heq : (fun y => (w (y.1 + v.1, y.2 + v.2) - w y) * f y) =
              fun y => w (y.1 + v.1, y.2 + v.2) * f y - w y * f y := by ext y; ring
          rw [heq, integral_sub hwf hwf_0, hwf0]
        have hsub2 : (∫ y, (w (y.1 + (-v.1), y.2 + (-v.2)) - w y) * f y) =
            (∫ y, w (y.1 + (-v.1), y.2 + (-v.2)) * f y) - d * (volume W).toReal := by
          have hwf_0 := integrable_shift_mul_of_memLp2 hw_lp hf_lp (0, 0)
          simp only [add_zero] at hwf_0
          have hwf_n := integrable_shift_mul_of_memLp2 hw_lp hf_lp (-v.1, -v.2)
          have heq : (fun y => (w (y.1 + (-v.1), y.2 + (-v.2)) - w y) * f y) =
              fun y => w (y.1 + (-v.1), y.2 + (-v.2)) * f y - w y * f y := by ext y; ring
          rw [heq, integral_sub hwf_n hwf_0, hwf0]
        have hsub3 : (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * w y) =
            autocorr2 w v - (volume W).toReal := by
          have hww_0 := integrable_shift_mul_of_memLp2 hw_lp hw_lp (0, 0)
          simp only [add_zero] at hww_0
          have heq : (fun y => (w (y.1 + v.1, y.2 + v.2) - w y) * w y) =
              fun y => w (y.1 + v.1, y.2 + v.2) * w y - w y * w y := by ext y; ring
          rw [heq, integral_sub hww hww_0, hww0]; rfl
        rw [h1, hsym, hsub1, hsub2, hsub3]; ring
      have hf_m : Measurable f := measurable_const.indicator hS'm
      have hw_m : Measurable w := measurable_const.indicator hWm
      have hf01 : (∀ y, 0 ≤ f y) ∧ (∀ y, f y ≤ 1) :=
        ⟨fun y => Set.indicator_nonneg (fun _ _ => by norm_num) _,
         fun y => by unfold f ind2 Set.indicator; split_ifs <;> norm_num⟩
      have hw01 : (∀ y, 0 ≤ w y) ∧ (∀ y, w y ≤ 1) :=
        ⟨fun y => Set.indicator_nonneg (fun _ _ => by norm_num) _,
         fun y => by unfold w ind2 Set.indicator; split_ifs <;> norm_num⟩
      have hvn : sqDist2 (-v.1, -v.2) (0, 0) ≤ r ^ 2 := by unfold sqDist2 at hv ⊢; linarith
      have hrR : r < R := by linarith only [hr3', hR10]
      have hb1 := shift_disk_diff_le (x₀ := x₀) (R := R) hr0' hrR hv hf_m hf01.1 hf01.2
      have hb2 := shift_disk_diff_le (x₀ := x₀) (R := R) hr0' hrR hvn hf_m hf01.1 hf01.2
      have hb3 := shift_disk_diff_le (x₀ := x₀) (R := R) hr0' hrR hv hw_m hw01.1 hw01.2
      have hvol_eq : (volume W).toReal = Real.pi * R ^ 2 := volume_disk2_toReal x₀ hRpos.le
      have h4pi : 4 * Real.pi * r * R ≤ (16 / R) * (volume W).toReal := by
        rw [hvol_eq]
        have heq : (16 / R) * (Real.pi * R ^ 2) = 16 * Real.pi * R := by field_simp [hRpos.ne']
        have hpiR : 0 ≤ Real.pi * R := mul_nonneg Real.pi_pos.le hRpos.le
        rw [heq]; nlinarith only [hr3', hpiR]
      rw [hexp]
      have ht1 := abs_add_le ((-d) * (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * f y) +
          (-d) * (∫ y, (w (y.1 + (-v.1), y.2 + (-v.2)) - w y) * f y))
          (d ^ 2 * (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * w y))
      have ht2 := abs_add_le ((-d) * (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * f y))
          ((-d) * (∫ y, (w (y.1 + (-v.1), y.2 + (-v.2)) - w y) * f y))
      have hd2_le1 : d ^ 2 ≤ 1 := by nlinarith only [hd_nn, hd_le1]
      have ht1_1 : |(-d) * (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * f y)| ≤ (16 / R) * (volume W).toReal := by
        rw [abs_mul, abs_neg, abs_of_nonneg hd_nn]
        have h1 : d * |∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * f y| ≤ 1 * (4 * Real.pi * r * R) :=
          mul_le_mul hd_le1 hb1 (abs_nonneg _) zero_le_one
        linarith only [h1, h4pi]
      have ht1_2 : |(-d) * (∫ y, (w (y.1 + (-v.1), y.2 + (-v.2)) - w y) * f y)| ≤ (16 / R) * (volume W).toReal := by
        rw [abs_mul, abs_neg, abs_of_nonneg hd_nn]
        have h2 : d * |∫ y, (w (y.1 + (-v.1), y.2 + (-v.2)) - w y) * f y| ≤ 1 * (4 * Real.pi * r * R) :=
          mul_le_mul hd_le1 hb2 (abs_nonneg _) zero_le_one
        linarith only [h2, h4pi]
      have ht1_3 : |d ^ 2 * (∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * w y)| ≤ (16 / R) * (volume W).toReal := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
        have h3 : d ^ 2 * |∫ y, (w (y.1 + v.1, y.2 + v.2) - w y) * w y| ≤ 1 * (4 * Real.pi * r * R) :=
          mul_le_mul hd2_le1 hb3 (abs_nonneg _) zero_le_one
        linarith only [h3, h4pi]
      have h36 : 3 * ((16 / R) * (volume W).toReal) = (48 / R) * (volume W).toReal := by ring
      linarith only [ht1, ht2, ht1_1, ht1_2, ht1_3, h36]
    unfold radAutocorr2
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hch := continuous_autocorr2_of_memLp2 hh_lp
    have hcf := continuous_autocorr2_of_memLp2 hf_lp
    have hih : IntervalIntegrable (fun θ => autocorr2 h (r * Real.cos θ, r * Real.sin θ)) volume 0 (2 * Real.pi) :=
      (hch.comp (by fun_prop)).intervalIntegrable _ _
    have hif : IntervalIntegrable (fun θ => autocorr2 f (r * Real.cos θ, r * Real.sin θ)) volume 0 (2 * Real.pi) :=
      (hcf.comp (by fun_prop)).intervalIntegrable _ _
    have hconst_eq : d ^ 2 * (volume W).toReal =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (d ^ 2 * (volume W).toReal) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [h2pi.ne']
    conv_lhs => rw [hconst_eq]
    have hrew : (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), autocorr2 h (r * Real.cos θ, r * Real.sin θ)) -
        ((1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), autocorr2 f (r * Real.cos θ, r * Real.sin θ)) -
         (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), d ^ 2 * (volume W).toReal)) =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (autocorr2 h (r * Real.cos θ, r * Real.sin θ) - (autocorr2 f (r * Real.cos θ, r * Real.sin θ) - d ^ 2 * (volume W).toReal)) := by
      rw [intervalIntegral.integral_sub hih (hif.sub intervalIntegrable_const),
        intervalIntegral.integral_sub hif intervalIntegrable_const]; ring
    rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr h2pi)]
    have hle := intervalIntegral.abs_integral_le_integral_abs
      (f := fun θ => autocorr2 h (r * Real.cos θ, r * Real.sin θ) -
        (autocorr2 f (r * Real.cos θ, r * Real.sin θ) - d ^ 2 * (volume W).toReal))
      (μ := volume) h2pi.le
    have hmono := intervalIntegral.integral_mono_on h2pi.le
      (hih.sub (hif.sub intervalIntegrable_const)).abs intervalIntegrable_const
      (fun θ _ => hpt_v (r * Real.cos θ, r * Real.sin θ) (by
        unfold sqDist2; have hs := Real.sin_sq_add_cos_sq θ
        have heq : (r * Real.cos θ - 0) ^ 2 + (r * Real.sin θ - 0) ^ 2 = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        rw [heq, hs, mul_one]))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hcancel : (1 / (2 * Real.pi)) * ((2 * Real.pi) * ((48 / R) * (volume W).toReal)) = (48 / R) * (volume W).toReal := by
      field_simp [h2pi.ne']
    calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), _|
        ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * ((48 / R) * (volume W).toReal)) :=
          mul_le_mul_of_nonneg_left (le_trans hle hmono) (one_div_pos.mpr h2pi).le
      _ = (48 / R) * (volume W).toReal := hcancel
  have hboch := bochner_autocorr_nonneg_l2 hh_lp
  have hboch_scaled : 0 ≤ (c0Int : ℝ) * autocorr2 h (0, 0) +
      (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 h (pqRadius pq)) pairClassesPQ cInInt).sum := by
    have hmul := mul_nonneg hD_pos.le hboch
    have hdist : ∀ (pqs : List (Int × Int)) (cs : List Int),
        (dRat : ℝ) * (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * radAutocorr2 h (pqRadius pq)) pqs cs).sum =
        (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 h (pqRadius pq)) pqs cs).sum := by
      intro pqs; induction pqs with
      | nil => intro cs; simp
      | cons pq pr ih =>
          intro cs; cases cs with | nil => simp | cons c cr =>
          simp only [List.zipWith_cons_cons, List.sum_cons, mul_add, ih]
          congr 1; field_simp [hD_pos.ne']
    rw [mul_add, hdist pairClassesPQ cInInt] at hmul
    have hc0 : (c0Int : ℝ) * autocorr2 h (0, 0) = (dRat : ℝ) * (((c0Int : ℝ) / (dRat : ℝ)) * autocorr2 h (0, 0)) := by
      field_simp [hD_pos.ne']
    linarith only [hmul, hc0]
  have hlist_err :
      (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 h (pqRadius pq)) pairClassesPQ cInInt).sum ≤
      (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 f (pqRadius pq)) pairClassesPQ cInInt).sum -
        (cInInt.sum : ℝ) * (d ^ 2 * (volume W).toReal) + C_sum * ((48 / R) * (volume W).toReal) := by
    have hgen : ∀ (pqs : List (Int × Int)) (cs : List Int),
        pqs.length = cs.length → (∀ pq ∈ pqs, pq ∈ pairClassesPQ) →
        (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 h (pqRadius pq)) pqs cs).sum ≤
        (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 f (pqRadius pq)) pqs cs).sum -
          (cs.sum : ℝ) * (d ^ 2 * (volume W).toReal) +
          (cs.map fun (c : Int) => |(c : ℝ)|).sum * ((48 / R) * (volume W).toReal) := by
      intro pqs; induction pqs with
      | nil => intro cs hl _; cases cs with | nil => simp | cons _ _ => simp at hl
      | cons pq pr ih =>
          intro cs hl hmem; cases cs with | nil => simp at hl | cons c cr =>
          simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, Int.cast_add, add_mul]
          have h1 := hrad_bd pq (hmem pq (List.mem_cons_self ..))
          have hterm : (c : ℝ) * radAutocorr2 h (pqRadius pq) ≤
              (c : ℝ) * (radAutocorr2 f (pqRadius pq) - d ^ 2 * (volume W).toReal) +
                |(c : ℝ)| * ((48 / R) * (volume W).toReal) := by
            have habs : |(c : ℝ) * (radAutocorr2 h (pqRadius pq) - (radAutocorr2 f (pqRadius pq) - d ^ 2 * (volume W).toReal))| ≤
                |(c : ℝ)| * ((48 / R) * (volume W).toReal) := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            linarith only [(abs_le.mp habs).2]
          have hrest := ih cr (by simpa using hl) (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
          linarith only [hterm, hrest]
    have hgen_ok : pairClassesPQ.length = cInInt.length := by decide
    exact hgen pairClassesPQ cInInt hgen_ok (fun _ h => h)
  have hcomb := e2Avg_comb_bound hRpos hS'm inter_subset_right hS'free
  have hvol_out : (volume (disk2 x₀ (R + 5))).toReal ≤ (1 + 15 / R) * (volume W).toReal := by
    dsimp only [W]
    rw [volume_disk2_toReal x₀ (by linarith), volume_disk2_toReal x₀ hRpos.le]
    have heq : (1 + 15 / R) * (Real.pi * R ^ 2) = Real.pi * (R ^ 2 + 15 * R) := by field_simp [hRpos.ne']
    rw [heq]; nlinarith only [Real.pi_pos, hR10]
  have hquad_vol : ((aInt : ℝ) * d ^ 2 + (eInt : ℝ) * d) * (volume W).toReal ≤
      ((bInt : ℝ) + K_err / R) * (volume W).toReal := by
    have hA_cast : (aInt : ℝ) = (c0Int : ℝ) + (cInInt.sum : ℝ) := by exact_mod_cast hA_eq
    have hE_cast : (eInt : ℝ) = (vInt.sum : ℝ) - (c0Int : ℝ) := by exact_mod_cast hE_eq.symm
    rw [hauto0] at hboch_scaled
    rw [hvol_S'] at hcomb
    have hcomb2 : (vInt.sum : ℝ) * (d * (volume W).toReal) +
        (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 f (pqRadius pq)) pairClassesPQ cInInt).sum ≤
        (bInt : ℝ) * ((1 + 15 / R) * (volume W).toReal) :=
      le_trans hcomb (mul_le_mul_of_nonneg_left hvol_out hB_R.le)
    have hK_ge : (48 * C_sum + 15 * (bInt : ℝ)) / R ≤ K_err / R :=
      div_le_div_of_nonneg_right (by dsimp only [K_err]; linarith) hRpos.le
    have hcomb3 : ((c0Int : ℝ) + (cInInt.sum : ℝ)) * d ^ 2 * (volume W).toReal +
        ((vInt.sum : ℝ) - (c0Int : ℝ)) * d * (volume W).toReal ≤
        ((bInt : ℝ) + (48 * C_sum + 15 * (bInt : ℝ)) / R) * (volume W).toReal := by
      have hre : ((bInt : ℝ) + (48 * C_sum + 15 * (bInt : ℝ)) / R) * (volume W).toReal =
          (bInt : ℝ) * ((1 + 15 / R) * (volume W).toReal) + C_sum * ((48 / R) * (volume W).toReal) := by ring
      have hreL : ((c0Int : ℝ) + (cInInt.sum : ℝ)) * d ^ 2 * (volume W).toReal +
          ((vInt.sum : ℝ) - (c0Int : ℝ)) * d * (volume W).toReal =
          (vInt.sum : ℝ) * (d * (volume W).toReal) - (c0Int : ℝ) * ((d - d ^ 2) * (volume W).toReal) +
          (cInInt.sum : ℝ) * (d ^ 2 * (volume W).toReal) := by ring
      linarith only [hboch_scaled, hlist_err, hcomb2, hre, hreL]
    rw [← hA_cast, ← hE_cast] at hcomb3
    calc ((aInt : ℝ) * d ^ 2 + (eInt : ℝ) * d) * (volume W).toReal
        = (aInt : ℝ) * d ^ 2 * (volume W).toReal + (eInt : ℝ) * d * (volume W).toReal := by ring
      _ ≤ ((bInt : ℝ) + (48 * C_sum + 15 * (bInt : ℝ)) / R) * (volume W).toReal := hcomb3
      _ ≤ ((bInt : ℝ) + K_err / R) * (volume W).toReal :=
          mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hK_ge) hV_pos.le
  have hquad : (aInt : ℝ) * d ^ 2 + (eInt : ℝ) * d ≤ (bInt : ℝ) + K_err / R :=
    le_of_mul_le_mul_right hquad_vol hV_pos
  have hlt_q : (aInt : ℝ) * d ^ 2 + (eInt : ℝ) * d < (aInt : ℝ) * pU ^ 2 + (eInt : ℝ) * pU := by
    dsimp only [slack] at hRK; linarith only [hquad, hRK]
  rw [← hU_eq]
  by_contra hgt
  push Not at hgt
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; unfold boundNum boundDen; norm_num
  have hsq_gt : pU ^ 2 < d ^ 2 := by nlinarith only [hgt, hpU_nn]
  nlinarith only [hA_R, hE_R, hgt, hsq_gt, hlt_q]

private def rect2 (x₀ : ℝ × ℝ) (L : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc x₀.1 (x₀.1 + L) ×ˢ Set.Icc x₀.2 (x₀.2 + L)

private lemma measurableSet_rect2 (x₀ : ℝ × ℝ) (L : ℝ) : MeasurableSet (rect2 x₀ L) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma volume_rect2_eq (x₀ : ℝ × ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume (rect2 x₀ L) = ENNReal.ofReal (L ^ 2) := by
  rw [rect2, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hL, sq]

private lemma preimage_rect2_eq_squareAt (u : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    e2Equiv ⁻¹' rect2 (e2Equiv u) L = squareAt u L := by
  ext p
  simp only [mem_preimage, rect2, mem_prod, mem_Icc, e2Equiv_apply, squareAt, mem_ofPred_eq]
  tauto

private lemma squareDensity_le_of_ball_bound (A : Set (EuclideanSpace ℝ (Fin 2)))
    (hAm : MeasurableSet A) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hball : ∀ x : EuclideanSpace ℝ (Fin 2), ballDensity A x R ≤ B)
    (u : EuclideanSpace ℝ (Fin 2)) {L : ℝ} (hL : 2 * R < L) :
    squareDensity A u L ≤ B + 4 * R / L := by
  have hLpos : 0 < L := by linarith
  have hLm2R : 0 ≤ L - 2 * R := by linarith
  set S : Set (ℝ × ℝ) := e2Equiv.symm ⁻¹' A
  have hSm : MeasurableSet S := hAm.preimage e2Equiv.symm.measurable
  set x₀ : ℝ × ℝ := e2Equiv u
  set Q : Set (ℝ × ℝ) := rect2 x₀ L
  set Qin : Set (ℝ × ℝ) := rect2 (x₀.1 + R, x₀.2 + R) (L - 2 * R)
  have hQm : MeasurableSet Q := measurableSet_rect2 x₀ L
  have hQinm : MeasurableSet Qin := measurableSet_rect2 _ _
  have hQin_sub : Qin ⊆ Q := by
    intro y hy
    simp only [Qin, Q, rect2, mem_prod, mem_Icc] at hy ⊢
    exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
  have hvolQ : volume Q = ENNReal.ofReal (L ^ 2) := volume_rect2_eq x₀ hLpos.le
  have hvolQin : volume Qin = ENNReal.ofReal ((L - 2 * R) ^ 2) := volume_rect2_eq _ hLm2R
  have hvolSq : volume (squareAt u L) = ENNReal.ofReal (L ^ 2) := by
    rw [← preimage_rect2_eq_squareAt, measurePreserving_e2Equiv.measure_preimage hQm.nullMeasurableSet, hvolQ]
  have hvolASq : volume (A ∩ squareAt u L) = volume (S ∩ Q) := by
    have hpre : e2Equiv ⁻¹' (S ∩ Q) = A ∩ squareAt u L := by
      rw [preimage_inter, preimage_rect2_eq_squareAt]
      ext p; simp [S]
    rw [← hpre, measurePreserving_e2Equiv.measure_preimage (hSm.inter hQm).nullMeasurableSet]
  have hdisk_le : ∀ x : ℝ × ℝ, volume (S ∩ disk2 x R) ≤ ENNReal.ofReal (B * (Real.pi * R ^ 2)) := by
    intro x
    set px := e2Equiv.symm x
    have hpre_disk : e2Equiv ⁻¹' disk2 x R = Metric.ball px R := by
      ext p; simp only [mem_preimage, disk2, mem_ofPred_eq, Metric.mem_ball]
      have hx : e2Equiv px = x := e2Equiv.apply_symm_apply x
      rw [← hx, ← dist_sq_eq_sqDist2]
      constructor
      · intro h; nlinarith [dist_nonneg (x := p) (y := px)]
      · intro h; exact pow_lt_pow_left₀ h dist_nonneg (by norm_num)
    have hpre_inter : e2Equiv ⁻¹' (S ∩ disk2 x R) = A ∩ Metric.ball px R := by
      rw [preimage_inter, hpre_disk]; ext p; simp [S]
    have hmeas_eq : volume (S ∩ disk2 x R) = volume (A ∩ Metric.ball px R) := by
      rw [← hpre_inter,
        measurePreserving_e2Equiv.measure_preimage (hSm.inter (measurableSet_disk2 x R)).nullMeasurableSet]
    have hvol_ball : volume (Metric.ball px R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
      rw [← hpre_disk, measurePreserving_e2Equiv.measure_preimage (measurableSet_disk2 x R).nullMeasurableSet,
        volume_disk2_eq_pi_mul_sq x hR.le]
    have hpiR2_pos : 0 < Real.pi * R ^ 2 := by positivity
    have hbd := hball px
    unfold ballDensity at hbd
    rw [hvol_ball, ENNReal.toReal_ofReal hpiR2_pos.le, div_le_iff₀ hpiR2_pos] at hbd
    have hfin : volume (S ∩ disk2 x R) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [volume_disk2_eq_pi_mul_sq x hR.le]; exact ENNReal.ofReal_ne_top)
        (measure_mono inter_subset_right)
    rw [← ENNReal.ofReal_toReal hfin, hmeas_eq]
    exact ENNReal.ofReal_le_ofReal hbd
  let E : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1 ∈ Q ∧ p.2 ∈ S ∧ sqDist2 p.2 p.1 < R ^ 2}
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 ∈ Q} := hQm.preimage measurable_fst
    have h2 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ S} := hSm.preimage measurable_snd
    have h3 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | sqDist2 p.2 p.1 < R ^ 2} :=
      measurableSet_lt (by unfold sqDist2; fun_prop) measurable_const
    exact h1.inter (h2.inter h3)
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ENNReal := E.indicator (fun _ => 1)
  have hFm : Measurable F := measurable_const.indicator hEm
  have hswap : (∫⁻ x : ℝ × ℝ, ∫⁻ y : ℝ × ℝ, F (x, y)) = ∫⁻ y : ℝ × ℝ, ∫⁻ x : ℝ × ℝ, F (x, y) :=
    lintegral_lintegral_swap (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure (ℝ × ℝ)))
      (f := fun x y => F (x, y))
      (show AEMeasurable (Function.uncurry fun x y => F (x, y)) (volume.prod volume) from hFm.aemeasurable)
  have hlhs_le : ∫⁻ x : ℝ × ℝ, ∫⁻ y : ℝ × ℝ, F (x, y) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) * (ENNReal.ofReal B * volume Q) := by
    have hinner : ∀ x : ℝ × ℝ, ∫⁻ y : ℝ × ℝ, F (x, y) ≤
        Q.indicator (fun _ => ENNReal.ofReal (B * (Real.pi * R ^ 2))) x := by
      intro x
      by_cases hx : x ∈ Q
      · rw [indicator_of_mem hx]
        have hEq : ∀ y, F (x, y) = (S ∩ disk2 x R).indicator 1 y := by
          intro y
          by_cases hy : y ∈ S ∩ disk2 x R
          · have hmem : (x, y) ∈ E := ⟨hx, hy.1, hy.2⟩
            simp [F, hmem, hy]
          · have hnot : (x, y) ∉ E := fun h => hy ⟨h.2.1, h.2.2⟩
            simp [F, hnot, hy]
        simp_rw [hEq]
        rw [lintegral_indicator_one (hSm.inter (measurableSet_disk2 x R))]
        exact hdisk_le x
      · rw [indicator_of_notMem hx]
        have hzero : ∀ y, F (x, y) = 0 := by
          intro y
          have hnot : (x, y) ∉ E := fun h => hx h.1
          simp [F, hnot]
        simp_rw [hzero]
        simp
    calc ∫⁻ x, ∫⁻ y, F (x, y)
        ≤ ∫⁻ x, Q.indicator (fun _ => ENNReal.ofReal (B * (Real.pi * R ^ 2))) x := lintegral_mono hinner
      _ = ENNReal.ofReal (B * (Real.pi * R ^ 2)) * volume Q := lintegral_indicator_const hQm _
      _ = ENNReal.ofReal (Real.pi * R ^ 2) * (ENNReal.ofReal B * volume Q) := by
          rw [ENNReal.ofReal_mul hB, mul_assoc, mul_left_comm]
  have hrhs_ge : ENNReal.ofReal (Real.pi * R ^ 2) * volume (S ∩ Qin) ≤
      ∫⁻ y : ℝ × ℝ, ∫⁻ x : ℝ × ℝ, F (x, y) := by
    have hinner : ∀ y : ℝ × ℝ,
        (S ∩ Qin).indicator (fun _ => ENNReal.ofReal (Real.pi * R ^ 2)) y ≤ ∫⁻ x : ℝ × ℝ, F (x, y) := by
      intro y
      by_cases hy : y ∈ S ∩ Qin
      · rw [indicator_of_mem hy]
        rw [← volume_disk2_eq_pi_mul_sq y hR.le, ← lintegral_indicator_one (measurableSet_disk2 y R)]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ disk2 y R
        · rw [indicator_of_mem hx]
          have hsq : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 < R ^ 2 := hx
          have hdx1 : |x.1 - y.1| ≤ R := by
            have h1 : (x.1 - y.1) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (x.2 - y.2)]
            have h2 : |x.1 - y.1| ≤ |R| := sq_le_sq.mp h1
            rwa [abs_of_pos hR] at h2
          have hdx2 : |x.2 - y.2| ≤ R := by
            have h1 : (x.2 - y.2) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (x.1 - y.1)]
            have h2 : |x.2 - y.2| ≤ |R| := sq_le_sq.mp h1
            rwa [abs_of_pos hR] at h2
          have hyin := hy.2
          simp only [Qin, rect2, mem_prod, mem_Icc] at hyin
          have hxQ : x ∈ Q := by
            simp only [Q, rect2, mem_prod, mem_Icc]
            have h1 := abs_le.mp hdx1; have h2 := abs_le.mp hdx2
            exact ⟨⟨by linarith [hyin.1.1, h1.1], by linarith [hyin.1.2, h1.2]⟩,
              ⟨by linarith [hyin.2.1, h2.1], by linarith [hyin.2.2, h2.2]⟩⟩
          have hsym : sqDist2 y x < R ^ 2 := by unfold sqDist2; nlinarith [hsq]
          have hmem : (x, y) ∈ E := ⟨hxQ, hy.1, hsym⟩
          simp [F, hmem]
        · rw [indicator_of_notMem hx]; exact zero_le
      · rw [indicator_of_notMem hy]; exact zero_le
    calc ENNReal.ofReal (Real.pi * R ^ 2) * volume (S ∩ Qin)
        = ∫⁻ y, (S ∩ Qin).indicator (fun _ => ENNReal.ofReal (Real.pi * R ^ 2)) y :=
          (lintegral_indicator_const (hSm.inter hQinm) _).symm
      _ ≤ ∫⁻ y, ∫⁻ x, F (x, y) := lintegral_mono hinner
  have hSin_fin : volume (S ∩ Qin) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hvolQin]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
  have hSin_le : volume (S ∩ Qin) ≤ ENNReal.ofReal B * volume Q := by
    have hmul : ENNReal.ofReal (Real.pi * R ^ 2) * volume (S ∩ Qin) ≤
        ENNReal.ofReal (Real.pi * R ^ 2) * (ENNReal.ofReal B * volume Q) :=
      le_trans hrhs_ge (hswap ▸ hlhs_le)
    have hrhs_fin : ENNReal.ofReal (Real.pi * R ^ 2) * (ENNReal.ofReal B * volume Q) ≠ ⊤ := by
      rw [hvolQ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    have hto := ENNReal.toReal_mono hrhs_fin hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hvolQ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal (sq_nonneg L)] at hto
    have hpiR2_pos : 0 < Real.pi * R ^ 2 := by positivity
    have htr : (volume (S ∩ Qin)).toReal ≤ B * L ^ 2 := by nlinarith
    rw [← ENNReal.ofReal_toReal hSin_fin, hvolQ, ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal htr
  have hshell : volume (Q \ Qin) = ENNReal.ofReal (L ^ 2 - (L - 2 * R) ^ 2) := by
    rw [measure_sdiff hQin_sub hQinm.nullMeasurableSet (by rw [hvolQin]; exact ENNReal.ofReal_ne_top),
      hvolQ, hvolQin, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  have hSQ_le : volume (S ∩ Q) ≤ ENNReal.ofReal (B * L ^ 2 + 4 * R * L) := by
    have hsub : S ∩ Q ⊆ (S ∩ Qin) ∪ (Q \ Qin) := by
      intro y ⟨hyS, hyQ⟩
      by_cases hyIn : y ∈ Qin
      · exact Or.inl ⟨hyS, hyIn⟩
      · exact Or.inr ⟨hyQ, hyIn⟩
    calc volume (S ∩ Q)
        ≤ volume ((S ∩ Qin) ∪ (Q \ Qin)) := measure_mono hsub
      _ ≤ volume (S ∩ Qin) + volume (Q \ Qin) := measure_union_le _ _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (L ^ 2) + ENNReal.ofReal (L ^ 2 - (L - 2 * R) ^ 2) := by
          rw [← hvolQ, ← hshell]; exact add_le_add hSin_le le_rfl
      _ = ENNReal.ofReal (B * L ^ 2 + (L ^ 2 - (L - 2 * R) ^ 2)) := by
          rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (by positivity) (by nlinarith)]
      _ ≤ ENNReal.ofReal (B * L ^ 2 + 4 * R * L) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
  unfold squareDensity
  rw [hvolASq, hvolSq, ENNReal.toReal_ofReal (sq_nonneg L), div_le_iff₀ (sq_pos_of_pos hLpos)]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSQ_le
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  have h4 : 4 * R / L * L ^ 2 = 4 * R * L := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hLpos.ne']
  have heq : (B + 4 * R / L) * L ^ 2 = B * L ^ 2 + 4 * R * L := by
    rw [add_mul, h4]
  linarith

theorem c100a_target_proved : TargetStatement := by
  have hsq_banach : ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet A → AvoidsUnitEquilateralTriangle A →
        squareUpperBanachDensity A ≤ (546519445 : ℝ) / (1000000000 : ℝ) := by
    intro A hAm hAfree
    obtain ⟨R₀, hR₀⟩ := ballDensity_eventually_le A hAm hAfree
    set R : ℝ := max R₀ 1
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hball : ∀ x, ballDensity A x R ≤ (546519445 : ℝ) / (1000000000 : ℝ) :=
      hR₀ R (le_max_left R₀ 1)
    have hB0 : (0 : ℝ) ≤ (546519445 : ℝ) / (1000000000 : ℝ) := by norm_num
    refine le_of_forall_pos_le_add fun ε hε => ?_
    unfold squareUpperBanachDensity
    refine Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (0 : ℝ)) ?_) ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 * R + 1)] with L hL
      have hLgt : 2 * R < L := by linarith
      have hbd : BddAbove (Set.range fun u => squareDensity A u L) :=
        ⟨(546519445 : ℝ) / (1000000000 : ℝ) + 4 * R / L, by
          rintro _ ⟨u, rfl⟩; exact squareDensity_le_of_ball_bound A hAm hRpos hB0 hball u hLgt⟩
      exact le_csSup_of_le hbd ⟨0, rfl⟩ (by unfold squareDensity; positivity)
    · filter_upwards [Filter.eventually_ge_atTop (max (2 * R + 1) (4 * R / ε))] with L hL
      have hLgt : 2 * R < L := by linarith [le_max_left (2 * R + 1) (4 * R / ε)]
      have hLpos : 0 < L := by linarith
      have h4R : 4 * R / L ≤ ε := by
        rw [div_le_iff₀ hLpos]
        have h2 : 4 * R / ε ≤ L := le_trans (le_max_right _ _) hL
        have := (div_le_iff₀ hε).mp h2
        linarith
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      linarith [squareDensity_le_of_ball_bound A hAm hRpos hB0 hball u hLgt]
  have hC_sq : C_100a_square ≤ (546519445 : ℝ) / (1000000000 : ℝ) := by
    unfold C_100a_square
    refine csSup_le ?_ ?_
    · exact ⟨squareUpperBanachDensity ∅, ∅, MeasurableSet.empty, fun _ hp => False.elim hp, rfl⟩
    · rintro d ⟨A, hAm, hAfree, rfl⟩
      exact hsq_banach A hAm hAfree
  have hbanach : ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet A → AvoidsUnitEquilateralTriangle A →
        upperBanachDensity A ≤ (546519445 : ℝ) / (1000000000 : ℝ) := by
    intro A hAm hAfree
    obtain ⟨R₀, hR₀⟩ := ballDensity_eventually_le A hAm hAfree
    unfold upperBanachDensity
    refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (0 : ℝ)) ?_) ?_
    · filter_upwards [Filter.eventually_ge_atTop (max R₀ 1)] with R hR
      have hbd : BddAbove (Set.range fun x => ballDensity A x R) :=
        ⟨(546519445 : ℝ) / (1000000000 : ℝ), by rintro _ ⟨x, rfl⟩; exact hR₀ R (le_trans (le_max_left _ _) hR) x⟩
      exact le_csSup_of_le hbd ⟨0, rfl⟩ (by unfold ballDensity; positivity)
    · filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
      exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hR₀ R hR x)
  have hdens : ∀ A : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet A → AvoidsUnitEquilateralTriangle A →
        upperDensity A ≤ (546519445 : ℝ) / (1000000000 : ℝ) := by
    intro A hAm hAfree
    obtain ⟨R₀, hR₀⟩ := ballDensity_eventually_le A hAm hAfree
    unfold upperDensity
    refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun R => by
      unfold ballDensity; positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop R₀] with R hR
    exact hR₀ R hR 0
  refine ⟨hsq_banach, hC_sq, hbanach, hdens, ?_⟩
  unfold C_100a
  refine csSup_le ?_ ?_
  · exact ⟨upperBanachDensity ∅, ∅, MeasurableSet.empty, fun _ hp => False.elim hp, rfl⟩
  · rintro d ⟨A, hAm, hAfree, rfl⟩
    exact hbanach A hAm hAfree

end C100a
