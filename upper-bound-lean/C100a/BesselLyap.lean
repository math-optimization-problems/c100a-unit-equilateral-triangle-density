module

public import C100a.BesselODE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import C100a.CombGeomCheck


@[expose] public section

namespace C100a

open Set MeasureTheory

theorem le_of_deriv_nonpos_ftc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Icc a b))
    (hnp : ∀ t ∈ Icc a b, f' t ≤ 0) : f b ≤ f a := by
  have hu : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (hu ▸ ht)) (hcont.intervalIntegrable_of_Icc hab)
  have hge : 0 ≤ ∫ t in a..b, (-f' t) :=
    intervalIntegral.integral_nonneg hab (fun t ht => by linarith [hnp t ht])
  rw [intervalIntegral.integral_neg] at hge
  linarith

theorem le_of_deriv_nonneg_ftc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Icc a b))
    (hnn : ∀ t ∈ Icc a b, 0 ≤ f' t) : f a ≤ f b := by
  have hu : Set.uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (hu ▸ ht)) (hcont.intervalIntegrable_of_Icc hab)
  have hge : 0 ≤ ∫ t in a..b, f' t :=
    intervalIntegral.integral_nonneg hab (fun t ht => hnn t ht)
  linarith

noncomputable def lyapunovU (z : ℝ) : ℝ :=
  (z + 1 / (2 * z)) * (besselJ0 z) ^ 2 + besselJ0 z * besselJ0Deriv z + z * (besselJ0Deriv z) ^ 2

theorem hasDerivAt_lyapunovU {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt lyapunovU (-(besselJ0 z) ^ 2 / (2 * z ^ 2)) z := by
  have hj := hasDerivAt_besselJ0 z
  have hjp := hasDerivAt_besselJ0Deriv z
  have h2z : (2 : ℝ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
  have hinv : HasDerivAt (fun t : ℝ => 1 / (2 * t)) (-1 / (2 * z ^ 2)) z := by
    have hm : HasDerivAt (fun t : ℝ => 2 * t) 2 z := by simpa using (hasDerivAt_id' z).const_mul 2
    have h1 := (hasDerivAt_const z (1 : ℝ)).fun_div hm h2z
    convert h1 using 1; field_simp [hz]; ring
  have hc1 : HasDerivAt (fun t : ℝ => t + 1 / (2 * t)) (1 + -1 / (2 * z ^ 2)) z :=
    (hasDerivAt_id' z).fun_add hinv
  have hsq1 : HasDerivAt (fun t : ℝ => (besselJ0 t) ^ 2) (2 * besselJ0 z * besselJ0Deriv z) z := by
    have h1 := hj.fun_mul hj
    have heq : (fun t => besselJ0 t * besselJ0 t) = fun t => (besselJ0 t) ^ 2 := by ext t; ring
    rw [heq] at h1; convert h1 using 1; ring
  have hsq2 : HasDerivAt (fun t : ℝ => (besselJ0Deriv t) ^ 2) (2 * besselJ0Deriv z * besselJ0Deriv2 z) z := by
    have h1 := hjp.fun_mul hjp
    have heq : (fun t => besselJ0Deriv t * besselJ0Deriv t) = fun t => (besselJ0Deriv t) ^ 2 := by ext t; ring
    rw [heq] at h1; convert h1 using 1; ring
  have htot := ((hc1.fun_mul hsq1).fun_add (hj.fun_mul hjp)).fun_add ((hasDerivAt_id' z).fun_mul hsq2)
  have hode := besselJ0_ode z
  have hdd : besselJ0Deriv2 z = -besselJ0 z - besselJ0Deriv z / z := by
    field_simp [hz]; linarith
  have hfun : lyapunovU = fun t => (t + 1 / (2 * t)) * (besselJ0 t) ^ 2 +
      besselJ0 t * besselJ0Deriv t + t * (besselJ0Deriv t) ^ 2 := rfl
  rw [hfun]
  convert htot using 1
  rw [hdd]; field_simp [hz]; ring

theorem continuous_besselJ0 : Continuous besselJ0 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_besselJ0 t).continuousAt

theorem continuous_besselJ0Deriv : Continuous besselJ0Deriv :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_besselJ0Deriv t).continuousAt

theorem lyapunovU_antitone {z0 z : ℝ} (hz0 : 0 < z0) (hle : z0 ≤ z) :
    lyapunovU z ≤ lyapunovU z0 := by
  refine le_of_deriv_nonpos_ftc hle
    (fun t ht => hasDerivAt_lyapunovU (ne_of_gt (lt_of_lt_of_le hz0 ht.1))) ?_ ?_
  · refine ContinuousOn.div ((continuous_besselJ0.pow 2).neg.continuousOn) (by fun_prop) ?_
    intro t ht; exact ne_of_gt (mul_pos (by norm_num) (pow_pos (lt_of_lt_of_le hz0 ht.1) 2))
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (besselJ0 t)]) (by positivity)

noncomputable def asympU (z : ℝ) : ℝ := Real.sqrt z * besselJ0 z

noncomputable def asympV (z : ℝ) : ℝ :=
  besselJ0 z / (2 * Real.sqrt z) + Real.sqrt z * besselJ0Deriv z

theorem asympU_sq_add_asympV_sq_le {z : ℝ} (hz : 0 < z) :
    (asympU z) ^ 2 + (asympV z) ^ 2 ≤ lyapunovU z := by
  unfold asympU asympV lyapunovU
  have hs : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  have hs4 : Real.sqrt z ^ 4 = z ^ 2 := by rw [show (4 : Nat) = 2 * 2 from rfl, pow_mul, hs]
  have hsne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hdiff : (z + 1 / (2 * z)) * besselJ0 z ^ 2 + besselJ0 z * besselJ0Deriv z + z * besselJ0Deriv z ^ 2 -
      ((Real.sqrt z * besselJ0 z) ^ 2 + (besselJ0 z / (2 * Real.sqrt z) + Real.sqrt z * besselJ0Deriv z) ^ 2) =
      besselJ0 z ^ 2 / (4 * z) := by
    field_simp [hz.ne', hsne]
    rw [hs, hs4]; ring
  have hnn : 0 ≤ besselJ0 z ^ 2 / (4 * z) := by positivity
  linarith

theorem abs_besselJ0_le_of_U {z0 z M : ℝ} (hz0 : 0 < z0) (hle : z0 ≤ z)
    (hM0 : 0 ≤ M) (hU : lyapunovU z0 ≤ M ^ 2) :
    |besselJ0 z| ≤ M / Real.sqrt z := by
  have hz : 0 < z := lt_of_lt_of_le hz0 hle
  have h1 : (asympU z) ^ 2 ≤ M ^ 2 := by
    have h2 := asympU_sq_add_asympV_sq_le hz
    have h3 := lyapunovU_antitone hz0 hle
    nlinarith [sq_nonneg (asympV z)]
  have h4 : |asympU z| ≤ M := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM0]
    exact Real.sqrt_le_sqrt h1
  unfold asympU at h4
  rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hz)] at h4
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hz)]
  linarith

theorem abs_besselJ0Deriv_le_of_U {z0 z M : ℝ} (hz0 : 0 < z0) (hle : z0 ≤ z)
    (hM0 : 0 ≤ M) (hU : lyapunovU z0 ≤ M ^ 2) :
    |besselJ0Deriv z| ≤ (1 + 1 / (2 * z)) * (M / Real.sqrt z) := by
  have hz : 0 < z := lt_of_lt_of_le hz0 hle
  have hspos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have h2zsq : 0 < 2 * z * Real.sqrt z := mul_pos (mul_pos (by norm_num) hz) hspos
  have h2 := asympU_sq_add_asympV_sq_le hz
  have h3 := lyapunovU_antitone hz0 hle
  have hu : |asympU z| ≤ M := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM0]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (asympV z)])
  have hv : |asympV z| ≤ M := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hM0]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (asympU z)])
  have hrel : besselJ0Deriv z = asympV z / Real.sqrt z - asympU z / (2 * z * Real.sqrt z) := by
    unfold asympU asympV
    have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
    field_simp [hz.ne', hspos.ne']
    rw [hsq]; ring
  rw [hrel]
  calc |asympV z / Real.sqrt z - asympU z / (2 * z * Real.sqrt z)|
      ≤ |asympV z / Real.sqrt z| + |asympU z / (2 * z * Real.sqrt z)| := abs_sub _ _
    _ = |asympV z| / Real.sqrt z + |asympU z| / (2 * z * Real.sqrt z) := by
        rw [abs_div, abs_div, abs_of_pos hspos, abs_of_pos h2zsq]
    _ ≤ M / Real.sqrt z + M / (2 * z * Real.sqrt z) :=
        add_le_add (div_le_div_of_nonneg_right hv hspos.le) (div_le_div_of_nonneg_right hu h2zsq.le)
    _ = (1 + 1 / (2 * z)) * (M / Real.sqrt z) := by field_simp [hz.ne', hspos.ne']

theorem hasDerivAt_asympU {z : ℝ} (hz : 0 < z) : HasDerivAt asympU (asympV z) z := by
  have h1 := (Real.hasDerivAt_sqrt hz.ne').fun_mul (hasDerivAt_besselJ0 z)
  have hfun : asympU = fun t => Real.sqrt t * besselJ0 t := rfl
  rw [hfun]; convert h1 using 1; unfold asympV; ring

theorem hasDerivAt_asympV {z : ℝ} (hz : 0 < z) :
    HasDerivAt asympV (-(1 + 1 / (4 * z ^ 2)) * asympU z) z := by
  have hs : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have h2s : (2 : ℝ) * Real.sqrt z ≠ 0 := mul_ne_zero (by norm_num) hs
  have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  have hsq4 : Real.sqrt z ^ 4 = z ^ 2 := by rw [show (4 : Nat) = 2 * 2 from rfl, pow_mul, hsq]
  have h1 := (hasDerivAt_besselJ0 z).fun_div ((Real.hasDerivAt_sqrt hz.ne').const_mul 2) h2s
  have h2 := (Real.hasDerivAt_sqrt hz.ne').fun_mul (hasDerivAt_besselJ0Deriv z)
  have htot := h1.fun_add h2
  have hode := besselJ0_ode z
  have hdd : besselJ0Deriv2 z = -besselJ0 z - besselJ0Deriv z / z := by
    field_simp [hz.ne']; linarith
  have hfun : asympV = fun t => besselJ0 t / (2 * Real.sqrt t) + Real.sqrt t * besselJ0Deriv t := rfl
  rw [hfun]
  convert htot using 1
  unfold asympU
  rw [hdd]; field_simp [hz.ne', hs]; rw [hsq, hsq4]; ring

theorem second_order_taylor_lower_bound {g g' g'' : ℝ → ℝ} {a b L2 : ℝ}
    (hab : a ≤ b) (hL2 : 0 ≤ L2)
    (hd1 : ∀ t, HasDerivAt g (g' t) t)
    (hd2 : ∀ t, HasDerivAt g' (g'' t) t)
    (hcont2 : Continuous g'')
    (hbd : ∀ t, |g'' t| ≤ L2) :
    let mid := (a + b) / 2
    let hw := (b - a) / 2
    ∀ x ∈ Icc a b, g mid - |g' mid| * hw - (L2 / 2) * hw ^ 2 ≤ g x := by
  intro mid hw x hx
  have hhw : 0 ≤ hw := by dsimp only [hw]; linarith
  have hcont1 : Continuous g' := continuous_iff_continuousAt.mpr fun t => (hd2 t).continuousAt
  have hsq_deriv : ∀ s, HasDerivAt (fun t : ℝ => (L2 / 2) * (t - mid) ^ 2) (L2 * (s - mid)) s := fun s => by
    have h1 := ((hasDerivAt_id' s).sub_const mid).fun_mul ((hasDerivAt_id' s).sub_const mid)
    have heq : (fun t : ℝ => (t - mid) * (t - mid)) = fun t => (t - mid) ^ 2 := by ext t; ring
    rw [heq] at h1
    convert h1.const_mul (L2 / 2) using 1; ring
  by_cases hxm : mid ≤ x
  · have hgp : ∀ t, mid ≤ t → g' mid - L2 * (t - mid) ≤ g' t := by
      intro t ht
      have hdf : ∀ s, HasDerivAt (fun u => g' u + L2 * (u - mid)) (g'' s + L2) s := fun s => by
        have h1 := (hd2 s).fun_add (((hasDerivAt_id' s).sub_const mid).const_mul L2)
        convert h1 using 1; ring
      have h1 := le_of_deriv_nonneg_ftc ht (fun s _ => hdf s)
        ((hcont2.add continuous_const).continuousOn)
        (fun s _ => by linarith [(abs_le.mp (hbd s)).1])
      simp only [sub_self, mul_zero, add_zero] at h1; linarith
    have hdf2 : ∀ s, HasDerivAt (fun u => g u - g' mid * (u - mid) + (L2 / 2) * (u - mid) ^ 2)
        (g' s - g' mid + L2 * (s - mid)) s := fun s => by
      have h1 := ((hd1 s).fun_sub (((hasDerivAt_id' s).sub_const mid).const_mul (g' mid))).fun_add (hsq_deriv s)
      convert h1 using 1; ring
    have h1 := le_of_deriv_nonneg_ftc hxm (fun s _ => hdf2 s)
      (((hcont1.sub continuous_const).add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
      (fun s hs => by linarith [hgp s hs.1])
    simp only [sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
    have hdx : 0 ≤ x - mid := by linarith
    have hdx_le : x - mid ≤ hw := by dsimp only [mid, hw]; linarith [hx.2]
    have hlin : -|g' mid| * hw ≤ g' mid * (x - mid) := by nlinarith [neg_abs_le (g' mid), abs_nonneg (g' mid)]
    have hsq : (x - mid) ^ 2 ≤ hw ^ 2 := by nlinarith
    nlinarith
  · have hmx : x ≤ mid := le_of_not_ge hxm
    have hgp : ∀ t, t ≤ mid → g' t ≤ g' mid + L2 * (mid - t) := by
      intro t ht
      have hdf : ∀ s, HasDerivAt (fun u => g' u + L2 * u) (g'' s + L2) s := fun s => by
        have h1 := (hd2 s).fun_add ((hasDerivAt_id' s).const_mul L2)
        convert h1 using 1; ring
      have h1 := le_of_deriv_nonneg_ftc ht (fun s _ => hdf s)
        ((hcont2.add continuous_const).continuousOn)
        (fun s _ => by linarith [(abs_le.mp (hbd s)).1])
      linarith
    have hdf2 : ∀ s, HasDerivAt (fun u => g u - g' mid * (u - mid) + (L2 / 2) * (u - mid) ^ 2)
        (g' s - g' mid + L2 * (s - mid)) s := fun s => by
      have h1 := ((hd1 s).fun_sub (((hasDerivAt_id' s).sub_const mid).const_mul (g' mid))).fun_add (hsq_deriv s)
      convert h1 using 1; ring
    have h1 := le_of_deriv_nonpos_ftc hmx (fun s _ => hdf2 s)
      (((hcont1.sub continuous_const).add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
      (fun s hs => by linarith [hgp s hs.2])
    simp only [sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
    have hdx : 0 ≤ mid - x := by linarith
    have hdx_le : mid - x ≤ hw := by dsimp only [mid, hw]; linarith [hx.1]
    have hlin : -|g' mid| * hw ≤ g' mid * (x - mid) := by nlinarith [le_abs_self (g' mid), abs_nonneg (g' mid)]
    have hsq : (x - mid) ^ 2 ≤ hw ^ 2 := by nlinarith
    nlinarith

end C100a
