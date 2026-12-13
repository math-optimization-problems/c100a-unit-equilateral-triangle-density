module

public import C100a.BesselLyap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open Set

noncomputable def asympA (z : ℝ) : ℝ := asympU z * Real.cos z - asympV z * Real.sin z
noncomputable def asympB (z : ℝ) : ℝ := asympU z * Real.sin z + asympV z * Real.cos z

noncomputable def asympA1 (z : ℝ) : ℝ :=
  asympA z + asympB z / (8 * z) + (asympA z * Real.cos (2 * z) + asympB z * Real.sin (2 * z)) / (16 * z ^ 2)

noncomputable def asympB1 (z : ℝ) : ℝ :=
  asympB z - asympA z / (8 * z) + (asympA z * Real.sin (2 * z) - asympB z * Real.cos (2 * z)) / (16 * z ^ 2)

theorem hasDerivAt_asympA {z : ℝ} (hz : 0 < z) :
    HasDerivAt asympA (asympU z * Real.sin z / (4 * z ^ 2)) z := by
  have h1 := (hasDerivAt_asympU hz).fun_mul (Real.hasDerivAt_cos z)
  have h2 := (hasDerivAt_asympV hz).fun_mul (Real.hasDerivAt_sin z)
  have hfun : asympA = fun t => asympU t * Real.cos t - asympV t * Real.sin t := rfl
  rw [hfun]; convert h1.fun_sub h2 using 1
  field_simp [hz.ne']; ring

theorem hasDerivAt_asympB {z : ℝ} (hz : 0 < z) :
    HasDerivAt asympB (-(asympU z * Real.cos z / (4 * z ^ 2))) z := by
  have h1 := (hasDerivAt_asympU hz).fun_mul (Real.hasDerivAt_sin z)
  have h2 := (hasDerivAt_asympV hz).fun_mul (Real.hasDerivAt_cos z)
  have hfun : asympB = fun t => asympU t * Real.sin t + asympV t * Real.cos t := rfl
  rw [hfun]; convert h1.fun_add h2 using 1
  field_simp [hz.ne']; ring

private lemma abs_lin_trig_le {a b θ M : ℝ} (hM : 0 ≤ M) (hsq : a ^ 2 + b ^ 2 ≤ M ^ 2) :
    |a * Real.cos θ + b * Real.sin θ| ≤ M := by
  have hcs : (a * Real.cos θ + b * Real.sin θ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : 0 ≤ (a * Real.sin θ - b * Real.cos θ) ^ 2 := sq_nonneg _
    nlinarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM]
  exact Real.sqrt_le_sqrt (le_trans hcs hsq)

theorem asympA_sq_add_B_sq (z : ℝ) :
    asympA z ^ 2 + asympB z ^ 2 = asympU z ^ 2 + asympV z ^ 2 := by
  unfold asympA asympB
  have h1 := Real.sin_sq_add_cos_sq z
  nlinarith

theorem hasDerivAt_asympA1 {z : ℝ} (hz : 0 < z) :
    HasDerivAt asympA1
      ((-(asympU z * Real.cos z / (4 * z ^ 2))) / (8 * z) +
       ((asympU z * Real.sin z / (4 * z ^ 2)) * Real.cos (2 * z) +
        (-(asympU z * Real.cos z / (4 * z ^ 2))) * Real.sin (2 * z)) / (16 * z ^ 2) -
       (asympA z * Real.cos (2 * z) + asympB z * Real.sin (2 * z)) / (8 * z ^ 3)) z := by
  have hA := hasDerivAt_asympA hz
  have hB := hasDerivAt_asympB hz
  have h2z : HasDerivAt (fun t : ℝ => 2 * t) 2 z := by simpa using (hasDerivAt_id' z).const_mul 2
  have hc2 : HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-Real.sin (2 * z) * 2) z := h2z.cos
  have hs2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * z) * 2) z := h2z.sin
  have ht2 := hB.fun_div ((hasDerivAt_id' z).const_mul 8) (by positivity)
  have hnum := (hA.fun_mul hc2).fun_add (hB.fun_mul hs2)
  have hden : HasDerivAt (fun t : ℝ => 16 * t ^ 2) (16 * (2 * z ^ 1)) z :=
    ((hasDerivAt_pow 2 z).const_mul 16)
  have ht3 := hnum.fun_div hden (by positivity)
  have htot := (hA.fun_add ht2).fun_add ht3
  have hfun : asympA1 = fun t => asympA t + asympB t / (8 * t) +
      (asympA t * Real.cos (2 * t) + asympB t * Real.sin (2 * t)) / (16 * t ^ 2) := rfl
  rw [hfun]; convert htot using 1
  have hu : asympU z = asympA z * Real.cos z + asympB z * Real.sin z := by
    have h1 : asympA z * Real.cos z + asympB z * Real.sin z = asympU z * (Real.sin z ^ 2 + Real.cos z ^ 2) := by
      unfold asympA asympB; ring
    rw [h1, Real.sin_sq_add_cos_sq, mul_one]
  have hc2e : Real.cos (2 * z) = 2 * Real.cos z ^ 2 - 1 := Real.cos_two_mul z
  have hs2e : Real.sin (2 * z) = 2 * Real.sin z * Real.cos z := Real.sin_two_mul z
  have hs2 : Real.sin z ^ 2 = 1 - Real.cos z ^ 2 := Real.sin_sq z
  rw [hu, hc2e, hs2e]
  field_simp [hz.ne']
  ring_nf; simp only [hs2]; ring

theorem hasDerivAt_asympB1 {z : ℝ} (hz : 0 < z) :
    HasDerivAt asympB1
      (-(asympU z * Real.sin z / (4 * z ^ 2)) / (8 * z) +
       ((asympU z * Real.sin z / (4 * z ^ 2)) * Real.sin (2 * z) -
        (-(asympU z * Real.cos z / (4 * z ^ 2))) * Real.cos (2 * z)) / (16 * z ^ 2) -
       (asympA z * Real.sin (2 * z) - asympB z * Real.cos (2 * z)) / (8 * z ^ 3)) z := by
  have hA := hasDerivAt_asympA hz
  have hB := hasDerivAt_asympB hz
  have h2z : HasDerivAt (fun t : ℝ => 2 * t) 2 z := by simpa using (hasDerivAt_id' z).const_mul 2
  have hc2 : HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-Real.sin (2 * z) * 2) z := h2z.cos
  have hs2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * z) * 2) z := h2z.sin
  have ht2 := hA.fun_div ((hasDerivAt_id' z).const_mul 8) (by positivity)
  have hnum := (hA.fun_mul hs2).fun_sub (hB.fun_mul hc2)
  have hden : HasDerivAt (fun t : ℝ => 16 * t ^ 2) (16 * (2 * z ^ 1)) z :=
    ((hasDerivAt_pow 2 z).const_mul 16)
  have ht3 := hnum.fun_div hden (by positivity)
  have htot := (hB.fun_sub ht2).fun_add ht3
  have hfun : asympB1 = fun t => asympB t - asympA t / (8 * t) +
      (asympA t * Real.sin (2 * t) - asympB t * Real.cos (2 * t)) / (16 * t ^ 2) := rfl
  rw [hfun]; convert htot using 1
  have hu : asympU z = asympA z * Real.cos z + asympB z * Real.sin z := by
    have h1 : asympA z * Real.cos z + asympB z * Real.sin z = asympU z * (Real.sin z ^ 2 + Real.cos z ^ 2) := by
      unfold asympA asympB; ring
    rw [h1, Real.sin_sq_add_cos_sq, mul_one]
  have hc2e : Real.cos (2 * z) = 2 * Real.cos z ^ 2 - 1 := Real.cos_two_mul z
  have hs2e : Real.sin (2 * z) = 2 * Real.sin z * Real.cos z := Real.sin_two_mul z
  have hs2 : Real.sin z ^ 2 = 1 - Real.cos z ^ 2 := Real.sin_sq z
  rw [hu, hc2e, hs2e]
  field_simp [hz.ne']
  rw [hs2]; ring

private theorem abs_sub_le_of_deriv_tail {f : ℝ → ℝ} {f' : ℝ → ℝ} {z0 z M : ℝ}
    (hz0 : 0 < z0) (hle : z0 ≤ z) (hM : 0 ≤ M)
    (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Icc z0 z))
    (hb : ∀ t, z0 ≤ t → |f' t| ≤ M * (5 / (32 * t ^ 3) + 1 / (64 * t ^ 4))) :
    |f z - f z0| ≤ M * (5 / (64 * z0 ^ 2) + 1 / (192 * z0 ^ 3)) := by
  let P : ℝ → ℝ := fun t => M * (5 / (64 * t ^ 2) + 1 / (192 * t ^ 3))
  let P' : ℝ → ℝ := fun t => -(M * (5 / (32 * t ^ 3) + 1 / (64 * t ^ 4)))
  have hP : ∀ t, 0 < t → HasDerivAt P (P' t) t := by
    intro t ht
    have h1 := (hasDerivAt_const t (5 : ℝ)).fun_div ((hasDerivAt_pow 2 t).const_mul 64) (by positivity)
    have h2 := (hasDerivAt_const t (1 : ℝ)).fun_div ((hasDerivAt_pow 3 t).const_mul 192) (by positivity)
    have htot := (h1.fun_add h2).const_mul M
    have hfun : P = fun s => M * (5 / (64 * s ^ 2) + 1 / (192 * s ^ 3)) := rfl
    rw [hfun]; convert htot using 1; dsimp only [P']; field_simp [ht.ne']; ring
  have hPcont : ContinuousOn P' (Icc z0 z) := by
    dsimp only [P']
    refine (ContinuousOn.const_mul (ContinuousOn.add ?_ ?_) M).neg
    · exact continuousOn_const.div (by fun_prop) (fun t ht => by have := lt_of_lt_of_le hz0 ht.1; positivity)
    · exact continuousOn_const.div (by fun_prop) (fun t ht => by have := lt_of_lt_of_le hz0 ht.1; positivity)
  have h1 := le_of_deriv_nonneg_ftc hle
    (fun t ht => (hd t (lt_of_lt_of_le hz0 ht.1)).fun_sub (hP t (lt_of_lt_of_le hz0 ht.1)))
    (hcont.sub hPcont)
    (fun t ht => by dsimp only [P']; linarith [(abs_le.mp (hb t ht.1)).1])
  have h2 := le_of_deriv_nonpos_ftc hle
    (fun t ht => (hd t (lt_of_lt_of_le hz0 ht.1)).fun_add (hP t (lt_of_lt_of_le hz0 ht.1)))
    (hcont.add hPcont)
    (fun t ht => by dsimp only [P']; linarith [(abs_le.mp (hb t ht.1)).2])
  have hPz : 0 ≤ P z := by dsimp only [P]; have := lt_of_lt_of_le hz0 hle; positivity
  rw [abs_le]; constructor <;> linarith

theorem asympA1_B1_diff_le {z0 z M : ℝ} (hz0 : 0 < z0) (hle : z0 ≤ z)
    (hM0 : 0 ≤ M) (hU : lyapunovU z0 ≤ M ^ 2) :
    |asympA1 z - asympA1 z0| ≤ M * (5 / (64 * z0 ^ 2) + 1 / (192 * z0 ^ 3)) ∧
    |asympB1 z - asympB1 z0| ≤ M * (5 / (64 * z0 ^ 2) + 1 / (192 * z0 ^ 3)) := by
  have hAB : ∀ t, z0 ≤ t → asympA t ^ 2 + asympB t ^ 2 ≤ M ^ 2 := fun t ht => by
    rw [asympA_sq_add_B_sq]
    exact le_trans (asympU_sq_add_asympV_sq_le (lt_of_lt_of_le hz0 ht)) (le_trans (lyapunovU_antitone hz0 ht) hU)
  have hUbd : ∀ t, z0 ≤ t → |asympU t| ≤ M := fun t ht => by
    have h1 := hAB t ht; rw [asympA_sq_add_B_sq] at h1
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM0]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (asympV t)])
  have hUcont : ContinuousOn asympU (Icc z0 z) :=
    (Real.continuous_sqrt.mul continuous_besselJ0).continuousOn
  have hVcont : ContinuousOn asympV (Icc z0 z) := by
    refine ContinuousOn.add ?_ (Real.continuous_sqrt.mul continuous_besselJ0Deriv).continuousOn
    exact continuous_besselJ0.continuousOn.div (by fun_prop)
      (fun t ht => ne_of_gt (mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_of_lt_of_le hz0 ht.1))))
  have hAcont : ContinuousOn asympA (Icc z0 z) :=
    (hUcont.mul Real.continuous_cos.continuousOn).sub (hVcont.mul Real.continuous_sin.continuousOn)
  have hBcont : ContinuousOn asympB (Icc z0 z) :=
    (hUcont.mul Real.continuous_sin.continuousOn).add (hVcont.mul Real.continuous_cos.continuousOn)
  constructor
  · refine abs_sub_le_of_deriv_tail hz0 hle hM0 (fun t ht => hasDerivAt_asympA1 ht) ?_ fun t ht => ?_
    · have hnz : ∀ t ∈ Icc z0 z, 0 < t := fun t ht => lt_of_lt_of_le hz0 ht.1
      have h1c : ContinuousOn (fun t => -(asympU t * Real.cos t / (4 * t ^ 2))) (Icc z0 z) :=
        ((hUcont.mul Real.continuous_cos.continuousOn).div (by fun_prop) (fun t ht => by have := hnz t ht; positivity)).neg
      have h2c : ContinuousOn (fun t => asympU t * Real.sin t / (4 * t ^ 2)) (Icc z0 z) :=
        (hUcont.mul Real.continuous_sin.continuousOn).div (by fun_prop) (fun t ht => by have := hnz t ht; positivity)
      refine ((h1c.div (by fun_prop) (fun t ht => by have := hnz t ht; positivity)).add
        (((h2c.mul (by fun_prop)).add (h1c.mul (by fun_prop))).div (by fun_prop)
          (fun t ht => by have := hnz t ht; positivity))).sub
        (((hAcont.mul (by fun_prop)).add (hBcont.mul (by fun_prop))).div (by fun_prop)
          (fun t ht => by have := hnz t ht; positivity))
    have ht0 : 0 < t := lt_of_lt_of_le hz0 ht
    have h1 : |(-(asympU t * Real.cos t / (4 * t ^ 2))) / (8 * t)| ≤ M / (32 * t ^ 3) := by
      rw [abs_div, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * t ^ 2),
          abs_of_pos (by positivity : (0 : ℝ) < 8 * t)]
      have hc : |asympU t| * |Real.cos t| ≤ M :=
        le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)) (hUbd t ht)
      calc |asympU t| * |Real.cos t| / (4 * t ^ 2) / (8 * t)
          = (|asympU t| * |Real.cos t|) / (32 * t ^ 3) := by ring
        _ ≤ M / (32 * t ^ 3) := div_le_div_of_nonneg_right hc (by positivity)
    have h2 : |((asympU t * Real.sin t / (4 * t ^ 2)) * Real.cos (2 * t) +
        (-(asympU t * Real.cos t / (4 * t ^ 2))) * Real.sin (2 * t)) / (16 * t ^ 2)| ≤ M / (64 * t ^ 4) := by
      have hfac : (asympU t * Real.sin t / (4 * t ^ 2)) * Real.cos (2 * t) +
          (-(asympU t * Real.cos t / (4 * t ^ 2))) * Real.sin (2 * t) =
          (asympU t / (4 * t ^ 2)) * (Real.sin t * Real.cos (2 * t) - Real.cos t * Real.sin (2 * t)) := by ring
      rw [hfac, ← Real.sin_sub, abs_div, abs_mul, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 4 * t ^ 2), abs_of_pos (by positivity : (0 : ℝ) < 16 * t ^ 2)]
      have hc : |asympU t| / (4 * t ^ 2) * |Real.sin (t - 2 * t)| ≤ M / (4 * t ^ 2) :=
        le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
          (div_le_div_of_nonneg_right (hUbd t ht) (by positivity))
      calc |asympU t| / (4 * t ^ 2) * |Real.sin (t - 2 * t)| / (16 * t ^ 2)
          ≤ M / (4 * t ^ 2) / (16 * t ^ 2) := div_le_div_of_nonneg_right hc (by positivity)
        _ = M / (64 * t ^ 4) := by ring
    have h3 : |(asympA t * Real.cos (2 * t) + asympB t * Real.sin (2 * t)) / (8 * t ^ 3)| ≤ M / (8 * t ^ 3) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * t ^ 3)]
      exact div_le_div_of_nonneg_right (abs_lin_trig_le hM0 (hAB t ht)) (by positivity)
    have htri := le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1 h2)) h3)
    linarith [show M / (32 * t ^ 3) + M / (64 * t ^ 4) + M / (8 * t ^ 3) =
        M * (5 / (32 * t ^ 3) + 1 / (64 * t ^ 4)) by ring]
  · refine abs_sub_le_of_deriv_tail hz0 hle hM0 (fun t ht => hasDerivAt_asympB1 ht) ?_ fun t ht => ?_
    · have hnz : ∀ t ∈ Icc z0 z, 0 < t := fun t ht => lt_of_lt_of_le hz0 ht.1
      have h1c : ContinuousOn (fun t => -(asympU t * Real.cos t / (4 * t ^ 2))) (Icc z0 z) :=
        ((hUcont.mul Real.continuous_cos.continuousOn).div (by fun_prop) (fun t ht => by have := hnz t ht; positivity)).neg
      have h2c : ContinuousOn (fun t => asympU t * Real.sin t / (4 * t ^ 2)) (Icc z0 z) :=
        (hUcont.mul Real.continuous_sin.continuousOn).div (by fun_prop) (fun t ht => by have := hnz t ht; positivity)
      refine ((h2c.neg.div (by fun_prop) (fun t ht => by have := hnz t ht; positivity)).add
        (((h2c.mul (by fun_prop)).sub (h1c.mul (by fun_prop))).div (by fun_prop)
          (fun t ht => by have := hnz t ht; positivity))).sub
        (((hAcont.mul (by fun_prop)).sub (hBcont.mul (by fun_prop))).div (by fun_prop)
          (fun t ht => by have := hnz t ht; positivity))
    have ht0 : 0 < t := lt_of_lt_of_le hz0 ht
    have h1 : |-(asympU t * Real.sin t / (4 * t ^ 2)) / (8 * t)| ≤ M / (32 * t ^ 3) := by
      rw [abs_div, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * t ^ 2),
          abs_of_pos (by positivity : (0 : ℝ) < 8 * t)]
      have hc : |asympU t| * |Real.sin t| ≤ M :=
        le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)) (hUbd t ht)
      calc |asympU t| * |Real.sin t| / (4 * t ^ 2) / (8 * t)
          = (|asympU t| * |Real.sin t|) / (32 * t ^ 3) := by ring
        _ ≤ M / (32 * t ^ 3) := div_le_div_of_nonneg_right hc (by positivity)
    have h2 : |((asympU t * Real.sin t / (4 * t ^ 2)) * Real.sin (2 * t) -
        (-(asympU t * Real.cos t / (4 * t ^ 2))) * Real.cos (2 * t)) / (16 * t ^ 2)| ≤ M / (64 * t ^ 4) := by
      have hfac : (asympU t * Real.sin t / (4 * t ^ 2)) * Real.sin (2 * t) -
          (-(asympU t * Real.cos t / (4 * t ^ 2))) * Real.cos (2 * t) =
          (asympU t / (4 * t ^ 2)) * (Real.cos t * Real.cos (2 * t) + Real.sin t * Real.sin (2 * t)) := by ring
      rw [hfac, ← Real.cos_sub, abs_div, abs_mul, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 4 * t ^ 2), abs_of_pos (by positivity : (0 : ℝ) < 16 * t ^ 2)]
      have hc : |asympU t| / (4 * t ^ 2) * |Real.cos (t - 2 * t)| ≤ M / (4 * t ^ 2) :=
        le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
          (div_le_div_of_nonneg_right (hUbd t ht) (by positivity))
      calc |asympU t| / (4 * t ^ 2) * |Real.cos (t - 2 * t)| / (16 * t ^ 2)
          ≤ M / (4 * t ^ 2) / (16 * t ^ 2) := div_le_div_of_nonneg_right hc (by positivity)
        _ = M / (64 * t ^ 4) := by ring
    have h3 : |(asympA t * Real.sin (2 * t) - asympB t * Real.cos (2 * t)) / (8 * t ^ 3)| ≤ M / (8 * t ^ 3) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * t ^ 3)]
      have hrew : asympA t * Real.sin (2 * t) - asympB t * Real.cos (2 * t) =
          (-asympB t) * Real.cos (2 * t) + asympA t * Real.sin (2 * t) := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right (abs_lin_trig_le hM0 ?_) (by positivity)
      nlinarith [hAB t ht]
    have htri := le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1 h2)) h3)
    linarith [show M / (32 * t ^ 3) + M / (64 * t ^ 4) + M / (8 * t ^ 3) =
        M * (5 / (32 * t ^ 3) + 1 / (64 * t ^ 4)) by ring]

theorem asymp_j0_approx_bound {z0 z M : ℝ} (hz0 : 0 < z0) (hle : z0 ≤ z)
    (hM0 : 0 ≤ M) (hU : lyapunovU z0 ≤ M ^ 2) :
    let e1 := M * (5 / (64 * z0 ^ 2) + 1 / (192 * z0 ^ 3))
    |besselJ0 z -
      ((asympA1 z0 - asympB1 z0 / (8 * z)) * Real.cos z +
       (asympB1 z0 + asympA1 z0 / (8 * z)) * Real.sin z) / Real.sqrt z| ≤
    ((283 / 200 : ℝ) * (1 + 1 / (8 * z)) * e1 + 5 * M / (64 * z ^ 2) + M / (128 * z ^ 3)) / Real.sqrt z := by
  intro e1
  have hz : 0 < z := lt_of_lt_of_le hz0 hle
  have hspos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hid : (asympA1 z - asympB1 z / (8 * z)) * Real.cos z +
      (asympB1 z + asympA1 z / (8 * z)) * Real.sin z =
      asympU z + 5 * asympU z / (64 * z ^ 2) + asympV z / (128 * z ^ 3) := by
    unfold asympA1 asympB1 asympA asympB
    have hc2 : Real.cos (2 * z) = 2 * Real.cos z ^ 2 - 1 := Real.cos_two_mul z
    have hs2e : Real.sin (2 * z) = 2 * Real.sin z * Real.cos z := Real.sin_two_mul z
    have hs2 : Real.sin z ^ 2 = 1 - Real.cos z ^ 2 := Real.sin_sq z
    have hs3 : Real.sin z ^ 3 = Real.sin z * (1 - Real.cos z ^ 2) := by linear_combination Real.sin z * hs2
    rw [hc2, hs2e]; field_simp [hz.ne']; ring_nf; simp only [hs2, hs3]; ring
  have hdiff := asympA1_B1_diff_le hz0 hle hM0 hU
  have he1 : 0 ≤ e1 := by dsimp only [e1]; positivity
  have h283 : (2 : ℝ) ≤ (283 / 200 : ℝ) ^ 2 := by norm_num
  have hAB1 : |(asympA1 z - asympA1 z0) * Real.cos z + (asympB1 z - asympB1 z0) * Real.sin z| ≤
      (283 / 200 : ℝ) * e1 := by
    refine abs_lin_trig_le (by positivity) ?_
    have ha : (asympA1 z - asympA1 z0) ^ 2 ≤ e1 ^ 2 := by nlinarith [abs_le.mp hdiff.1]
    have hb : (asympB1 z - asympB1 z0) ^ 2 ≤ e1 ^ 2 := by nlinarith [abs_le.mp hdiff.2]
    nlinarith [h283, sq_nonneg e1]
  have hAB2 : |(-(asympB1 z - asympB1 z0)) * Real.cos z + (asympA1 z - asympA1 z0) * Real.sin z| ≤
      (283 / 200 : ℝ) * e1 := by
    refine abs_lin_trig_le (by positivity) ?_
    have ha : (asympA1 z - asympA1 z0) ^ 2 ≤ e1 ^ 2 := by nlinarith [abs_le.mp hdiff.1]
    have hb : (asympB1 z - asympB1 z0) ^ 2 ≤ e1 ^ 2 := by nlinarith [abs_le.mp hdiff.2]
    nlinarith [h283, sq_nonneg e1]
  have huv := le_trans (asympU_sq_add_asympV_sq_le hz) (le_trans (lyapunovU_antitone hz0 hle) hU)
  have hu : |asympU z| ≤ M := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM0]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (asympV z)])
  have hv : |asympV z| ≤ M := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM0]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (asympU z)])
  have hsplit : asympU z - ((asympA1 z0 - asympB1 z0 / (8 * z)) * Real.cos z +
        (asympB1 z0 + asympA1 z0 / (8 * z)) * Real.sin z) =
      ((asympA1 z - asympA1 z0) * Real.cos z + (asympB1 z - asympB1 z0) * Real.sin z) +
      ((-(asympB1 z - asympB1 z0)) * Real.cos z + (asympA1 z - asympA1 z0) * Real.sin z) / (8 * z) -
      5 * asympU z / (64 * z ^ 2) - asympV z / (128 * z ^ 3) := by
    linear_combination -hid
  have hnum_bd : |asympU z - ((asympA1 z0 - asympB1 z0 / (8 * z)) * Real.cos z +
        (asympB1 z0 + asympA1 z0 / (8 * z)) * Real.sin z)| ≤
      (283 / 200 : ℝ) * (1 + 1 / (8 * z)) * e1 + 5 * M / (64 * z ^ 2) + M / (128 * z ^ 3) := by
    rw [hsplit]
    have h64 : (0 : ℝ) < 64 * z ^ 2 := by positivity
    have h128 : (0 : ℝ) < 128 * z ^ 3 := by positivity
    have ht1 : |((-(asympB1 z - asympB1 z0)) * Real.cos z + (asympA1 z - asympA1 z0) * Real.sin z) / (8 * z)| ≤
        (283 / 200 : ℝ) * e1 / (8 * z) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * z)]
      exact div_le_div_of_nonneg_right hAB2 (by positivity)
    have ht2 : |5 * asympU z / (64 * z ^ 2)| ≤ 5 * M / (64 * z ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos h64]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) h64.le
    have ht3 : |asympV z / (128 * z ^ 3)| ≤ M / (128 * z ^ 3) := by
      rw [abs_div, abs_of_pos h128]
      exact div_le_div_of_nonneg_right hv h128.le
    have htri := le_trans (abs_sub _ _) (add_le_add (le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hAB1 ht1)) ht2)) ht3)
    linarith [show (283 / 200 : ℝ) * e1 + (283 / 200 : ℝ) * e1 / (8 * z) =
        (283 / 200 : ℝ) * (1 + 1 / (8 * z)) * e1 by ring]
  have hjb : besselJ0 z = asympU z / Real.sqrt z := by unfold asympU; field_simp [hspos.ne']
  rw [hjb, ← sub_div, abs_div, abs_of_pos hspos]
  exact div_le_div_of_nonneg_right hnum_bd hspos.le

theorem asymp_j0Deriv_approx_bound {z0 z M : ℝ} (hz0 : 0 < z0) (hle : z0 ≤ z)
    (hM0 : 0 ≤ M) (hU : lyapunovU z0 ≤ M ^ 2) :
    let e1 := M * (5 / (64 * z0 ^ 2) + 1 / (192 * z0 ^ 3))
    |besselJ0Deriv z - (-asympA1 z0 * Real.sin z + asympB1 z0 * Real.cos z) / Real.sqrt z| ≤
    ((283 / 200 : ℝ) * e1 + 3 * M / (8 * z) + M / (16 * z ^ 2)) / Real.sqrt z := by
  intro e1
  have hz : 0 < z := lt_of_lt_of_le hz0 hle
  have hspos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  have hid : -asympA1 z * Real.sin z + asympB1 z * Real.cos z =
      asympV z - asympU z / (8 * z) - asympV z / (16 * z ^ 2) := by
    unfold asympA1 asympB1 asympA asympB
    have hc2 : Real.cos (2 * z) = 2 * Real.cos z ^ 2 - 1 := Real.cos_two_mul z
    have hs2e : Real.sin (2 * z) = 2 * Real.sin z * Real.cos z := Real.sin_two_mul z
    have hs2 : Real.sin z ^ 2 = 1 - Real.cos z ^ 2 := Real.sin_sq z
    have hs3 : Real.sin z ^ 3 = Real.sin z * (1 - Real.cos z ^ 2) := by linear_combination Real.sin z * hs2
    rw [hc2, hs2e]; field_simp [hz.ne']; ring_nf; simp only [hs2, hs3]; ring
  have hrel : besselJ0Deriv z = (asympV z - asympU z / (2 * z)) / Real.sqrt z := by
    unfold asympU asympV; field_simp [hz.ne', hspos.ne']; rw [hsq]; ring
  have hdiff := asympA1_B1_diff_le hz0 hle hM0 hU
  have he1 : 0 ≤ e1 := by dsimp only [e1]; positivity
  have h283 : (2 : ℝ) ≤ (283 / 200 : ℝ) ^ 2 := by norm_num
  have hAB : |(asympB1 z - asympB1 z0) * Real.cos z + (-(asympA1 z - asympA1 z0)) * Real.sin z| ≤
      (283 / 200 : ℝ) * e1 := by
    refine abs_lin_trig_le (by positivity) ?_
    have ha : (asympA1 z - asympA1 z0) ^ 2 ≤ e1 ^ 2 := by nlinarith [abs_le.mp hdiff.1]
    have hb : (asympB1 z - asympB1 z0) ^ 2 ≤ e1 ^ 2 := by nlinarith [abs_le.mp hdiff.2]
    nlinarith [h283, sq_nonneg e1]
  have huv := le_trans (asympU_sq_add_asympV_sq_le hz) (le_trans (lyapunovU_antitone hz0 hle) hU)
  have hu : |asympU z| ≤ M := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM0]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (asympV z)])
  have hv : |asympV z| ≤ M := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM0]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (asympU z)])
  have hsplit : (asympV z - asympU z / (2 * z)) - (-asympA1 z0 * Real.sin z + asympB1 z0 * Real.cos z) =
      ((asympB1 z - asympB1 z0) * Real.cos z + (-(asympA1 z - asympA1 z0)) * Real.sin z) -
      3 * asympU z / (8 * z) + asympV z / (16 * z ^ 2) := by
    linear_combination -hid
  rw [hrel, ← sub_div, abs_div, abs_of_pos hspos]
  refine div_le_div_of_nonneg_right ?_ hspos.le
  rw [hsplit]
  have h8 : (0 : ℝ) < 8 * z := by positivity
  have h16 : (0 : ℝ) < 16 * z ^ 2 := by positivity
  have ht1 : |3 * asympU z / (8 * z)| ≤ 3 * M / (8 * z) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos h8]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) h8.le
  have ht2 : |asympV z / (16 * z ^ 2)| ≤ M / (16 * z ^ 2) := by
    rw [abs_div, abs_of_pos h16]
    exact div_le_div_of_nonneg_right hv h16.le
  exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_sub _ _) (add_le_add hAB ht1)) ht2)

end C100a
