module

public import C100a.BochnerLip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace C100a

open Set

theorem checkOneBochSegMode_sound (coarse : Bool) {ga gb : Int} (hchk : checkOneBochSegMode coarse ga gb = true)
    (ξ : ℝ) (hlo : fixedVal bochBase (ga * gridStep) ≤ ξ)
    (hhi : ξ ≤ fixedVal bochBase (gb * gridStep)) :
    0 ≤ bochnerG ξ := by
  unfold checkOneBochSegMode at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hga0, hgab, heven⟩, hall, hpass⟩
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have hgs : 0 ≤ gridStep := by decide
  set a := ga * gridStep
  set mid := ((ga + gb) / 2) * gridStep
  set hw := ((gb - ga) / 2) * gridStep
  have ha0 : 0 ≤ a := mul_nonneg hga0 hgs
  have hmid_eq : fixedVal bochBase mid = (fixedVal bochBase (ga * gridStep) + fixedVal bochBase (gb * gridStep)) / 2 := by
    unfold fixedVal; dsimp only [mid]
    have hdiv : 2 * ((ga + gb) / 2) = ga + gb := by omega
    have hdivR : (2 : ℝ) * (((ga + gb) / 2 : Int) : ℝ) = (ga : ℝ) + (gb : ℝ) := by exact_mod_cast hdiv
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul]
    calc (((ga + gb) / 2 : Int) : ℝ) * (gridStep : ℝ) / (bochBase : ℝ)
        = (2 * (((ga + gb) / 2 : Int) : ℝ)) * (gridStep : ℝ) / (2 * (bochBase : ℝ)) := by ring
      _ = ((ga : ℝ) + (gb : ℝ)) * (gridStep : ℝ) / (2 * (bochBase : ℝ)) := by rw [hdivR]
      _ = ((ga : ℝ) * (gridStep : ℝ) / (bochBase : ℝ) + (gb : ℝ) * (gridStep : ℝ) / (bochBase : ℝ)) / 2 := by ring
  have hhw_eq : fixedVal bochBase hw = (fixedVal bochBase (gb * gridStep) - fixedVal bochBase (ga * gridStep)) / 2 := by
    unfold fixedVal; dsimp only [hw]
    have hdiv : 2 * ((gb - ga) / 2) = gb - ga := by omega
    have hdivR : (2 : ℝ) * (((gb - ga) / 2 : Int) : ℝ) = (gb : ℝ) - (ga : ℝ) := by exact_mod_cast hdiv
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul]
    calc (((gb - ga) / 2 : Int) : ℝ) * (gridStep : ℝ) / (bochBase : ℝ)
        = (2 * (((gb - ga) / 2 : Int) : ℝ)) * (gridStep : ℝ) / (2 * (bochBase : ℝ)) := by ring
      _ = ((gb : ℝ) - (ga : ℝ)) * (gridStep : ℝ) / (2 * (bochBase : ℝ)) := by rw [hdivR]
      _ = ((gb : ℝ) * (gridStep : ℝ) / (bochBase : ℝ) - (ga : ℝ) * (gridStep : ℝ) / (bochBase : ℝ)) / 2 := by ring
  have hready : radIvLits.all (fun ri => checkZReadyVal coarse (ri.mul bochBase (FixedIv.point mid))) = true := by
    rw [List.all_eq_true]; intro ri hri
    have h1 := List.all_eq_true.mp hall ri hri
    simp only [Bool.and_eq_true] at h1; exact h1.1
  have ha_ok : radIvLits.all (fun ri =>
      let za := ri.mul bochBase (FixedIv.point a)
      decide (0 ≤ za.lo) &&
      (if 30 * (bochBase : Int) ≤ za.lo then decide (0 < (za.sqrtNonneg bochBase).lo) else true)) = true := by
    rw [List.all_eq_true]; intro ri hri
    have h1 := List.all_eq_true.mp hall ri hri
    simp only [Bool.and_eq_true] at h1 ⊢; exact h1.2
  have hgm := evalGIv_sound coarse mid hready
  by_cases h1st : 0 ≤ (evalGIv coarse mid).lo - ((FixedIv.point (localLipHi a)).mul bochBase (FixedIv.point hw)).hi
  · have hdist : |ξ - fixedVal bochBase mid| ≤ fixedVal bochBase hw := by
      rw [hmid_eq, hhw_eq, abs_le]; constructor <;> linarith
    have hcontG' : Continuous bochnerGDeriv :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bochnerGDeriv t).continuousAt
    have hmv : |bochnerG ξ - bochnerG (fixedVal bochBase mid)| ≤
        fixedVal bochBase (localLipHi a) * |ξ - fixedVal bochBase mid| := by
      set L := fixedVal bochBase (localLipHi a)
      have hmid_ge : fixedVal bochBase a ≤ fixedVal bochBase mid := by
        rw [hmid_eq]; dsimp only [a]; linarith
      have hd_add : ∀ t, HasDerivAt (fun s => bochnerG s + L * s) (bochnerGDeriv t + L) t := fun t => by
        have h1 := (hasDerivAt_bochnerG t).fun_add ((hasDerivAt_id' t).const_mul L)
        convert h1 using 1; ring
      have hd_sub : ∀ t, HasDerivAt (fun s => bochnerG s - L * s) (bochnerGDeriv t - L) t := fun t => by
        have h1 := (hasDerivAt_bochnerG t).fun_sub ((hasDerivAt_id' t).const_mul L)
        convert h1 using 1; ring
      rcases le_total (fixedVal bochBase mid) ξ with hle | hle
      · have h1 := le_of_deriv_nonneg_ftc hle (fun t _ => hd_add t)
          (by fun_prop : Continuous (fun t => bochnerGDeriv t + L)).continuousOn
          (fun t ht => by linarith [(abs_le.mp (abs_bochnerGDeriv_le_localLip a ha0 ha_ok t (le_trans hmid_ge ht.1))).1])
        have h2 := le_of_deriv_nonpos_ftc hle (fun t _ => hd_sub t)
          (by fun_prop : Continuous (fun t => bochnerGDeriv t - L)).continuousOn
          (fun t ht => by linarith [(abs_le.mp (abs_bochnerGDeriv_le_localLip a ha0 ha_ok t (le_trans hmid_ge ht.1))).2])
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_le]; constructor <;> linarith
      · have h1 := le_of_deriv_nonneg_ftc hle (fun t _ => hd_add t)
          (by fun_prop : Continuous (fun t => bochnerGDeriv t + L)).continuousOn
          (fun t ht => by linarith [(abs_le.mp (abs_bochnerGDeriv_le_localLip a ha0 ha_ok t (le_trans hlo ht.1))).1])
        have h2 := le_of_deriv_nonpos_ftc hle (fun t _ => hd_sub t)
          (by fun_prop : Continuous (fun t => bochnerGDeriv t - L)).continuousOn
          (fun t ht => by linarith [(abs_le.mp (abs_bochnerGDeriv_le_localLip a ha0 ha_ok t (le_trans hlo ht.1))).2])
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_le]; constructor <;> linarith
    have hLnn : 0 ≤ fixedVal bochBase (localLipHi a) :=
      le_trans (abs_nonneg _) (abs_bochnerGDeriv_le_localLip a ha0 ha_ok (fixedVal bochBase a) (le_refl _))
    have hprod := FixedIv.mul_sound bochBase_pos (FixedIv.point_sound bochBase (localLipHi a))
      (FixedIv.point_sound bochBase hw)
    have h1 := (abs_le.mp hmv).1
    have h2 : fixedVal bochBase (localLipHi a) * |ξ - fixedVal bochBase mid| ≤
        fixedVal bochBase ((FixedIv.point (localLipHi a)).mul bochBase (FixedIv.point hw)).hi :=
      le_trans (mul_le_mul_of_nonneg_left hdist hLnn) hprod.2
    have h3 : fixedVal bochBase ((FixedIv.point (localLipHi a)).mul bochBase (FixedIv.point hw)).hi ≤
        fixedVal bochBase (evalGIv coarse mid).lo := by
      unfold fixedVal; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : _ ≤ _)) hbr.le
    linarith [hgm.1]
  · simp only [h1st, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpass
    rcases hpass with ⟨hreadyD, hpass⟩
    have hgp := evalGDerivIv_sound coarse mid hreadyD
    set gp := evalGDerivIv coarse mid
    set gpAbs := max (-gp.lo) gp.hi
    have habs_gp : |bochnerGDeriv (fixedVal bochBase mid)| ≤ fixedVal bochBase gpAbs := by
      rw [abs_le]; unfold fixedVal
      have h1 : -((gpAbs : Int) : ℝ) ≤ (gp.lo : ℝ) := by
        have : ((-gp.lo : Int) : ℝ) ≤ (gpAbs : Int) := by exact_mod_cast le_max_left (-gp.lo) gp.hi
        rw [Int.cast_neg] at this; linarith
      have h2 : (gp.hi : ℝ) ≤ (gpAbs : Int) := by exact_mod_cast le_max_right (-gp.lo) gp.hi
      constructor
      · have := div_le_div_of_nonneg_right h1 hbr.le; rw [neg_div] at this; exact le_trans this hgp.1
      · exact le_trans hgp.2 (div_le_div_of_nonneg_right h2 hbr.le)
    have hL2nn : 0 ≤ 2 * fixedVal bochBase l2HalfLit.hi :=
      le_trans (abs_nonneg _) (abs_bochnerGDeriv2_le_two_l2Half 0)
    have hcontG2 : Continuous bochnerGDeriv2 := by
      have hzw : ∀ (xs : List (Int × Int)) (ys : List Int) (t : ℝ),
          List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * (pqRadius pq) ^ 2 * besselJ0Deriv2 (pqRadius pq * t)) xs ys =
          (xs.zip ys).map (fun p => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)) := by
        intro xs; induction xs with
        | nil => intro ys t; rfl
        | cons x xr ih =>
            intro ys t; cases ys with
            | nil => rfl
            | cons y yr =>
                change _ :: List.zipWith _ xr yr = _ :: (xr.zip yr).map _
                rw [ih yr t]
      have hrew : bochnerGDeriv2 = fun t =>
          ((List.zip pairClassesPQ cInInt).map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)).sum := by
        ext t; unfold bochnerGDeriv2; rw [hzw]
      rw [hrew]
      have hcb2 : Continuous besselJ0Deriv2 := by
        unfold besselJ0Deriv2
        refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 (2 * Real.pi))
      have hlist : ∀ L : List ((Int × Int) × Int),
          Continuous (fun t => (L.map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)).sum) := by
        intro L; induction L with
        | nil => simpa using continuous_const
        | cons p r ih =>
            have hterm : Continuous (fun t => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)) := by
              fun_prop
            simp only [List.map_cons, List.sum_cons]
            fun_prop
      exact hlist _
    have h2nd := second_order_taylor_lower_bound (a := fixedVal bochBase (ga * gridStep))
      (b := fixedVal bochBase (gb * gridStep)) (L2 := 2 * fixedVal bochBase l2HalfLit.hi)
      (le_trans hlo hhi) hL2nn hasDerivAt_bochnerG hasDerivAt_bochnerGDeriv hcontG2 abs_bochnerGDeriv2_le_two_l2Half
      ξ ⟨hlo, hhi⟩
    rw [← hmid_eq, ← hhw_eq] at h2nd
    have hhw_nn : 0 ≤ fixedVal bochBase hw := by rw [hhw_eq]; linarith
    have ht1_iv := FixedIv.mul_sound bochBase_pos (FixedIv.point_sound bochBase gpAbs)
      (FixedIv.point_sound bochBase hw)
    have hsq_hw : ((FixedIv.point hw).sqr bochBase).contains bochBase ((fixedVal bochBase hw) ^ 2) := by
      simpa [sq] using FixedIv.sqr_sound bochBase_pos (FixedIv.point_sound bochBase hw)
    have hl2_self : l2HalfLit.contains bochBase (fixedVal bochBase l2HalfLit.hi) :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by decide : l2HalfLit.lo ≤ l2HalfLit.hi)) hbr.le, le_refl _⟩
    have ht2_iv := FixedIv.mul_sound bochBase_pos hl2_self hsq_hw
    have h1 : |bochnerGDeriv (fixedVal bochBase mid)| * fixedVal bochBase hw ≤
        fixedVal bochBase ((FixedIv.point gpAbs).mul bochBase (FixedIv.point hw)).hi :=
      le_trans (mul_le_mul_of_nonneg_right habs_gp hhw_nn) ht1_iv.2
    have h2 : (2 * fixedVal bochBase l2HalfLit.hi / 2) * (fixedVal bochBase hw) ^ 2 ≤
        fixedVal bochBase (l2HalfLit.mul bochBase ((FixedIv.point hw).sqr bochBase)).hi := by
      have hsimp : 2 * fixedVal bochBase l2HalfLit.hi / 2 = fixedVal bochBase l2HalfLit.hi := by ring
      rw [hsimp]; exact ht2_iv.2
    have hsum_le : fixedVal bochBase ((FixedIv.point gpAbs).mul bochBase (FixedIv.point hw)).hi +
        fixedVal bochBase (l2HalfLit.mul bochBase ((FixedIv.point hw).sqr bochBase)).hi ≤
        fixedVal bochBase (evalGIv coarse mid).lo := by
      unfold fixedVal; rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : _ ≤ _)) hbr.le
    linarith [hgm.1, h2nd]

private theorem fixedVal_grid_mono {a b : Int} (h : a ≤ b) :
    fixedVal bochBase (a * gridStep) ≤ fixedVal bochBase (b * gridStep) := by
  have hgs : 0 ≤ gridStep := by decide
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  unfold fixedVal
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.mul_le_mul_of_nonneg_right h hgs) hbr.le

theorem checkOneBochSegLip_sound (coarse : Bool) {a0g lip ga gb : Int}
    (ha0_le : a0g ≤ ga) (hlip : ∀ t : ℝ, fixedVal bochBase (a0g * gridStep) ≤ t → |bochnerGDeriv t| ≤ fixedVal bochBase lip)
    (hchk : checkOneBochSegLip coarse lip ga gb = true)
    (ξ : ℝ) (hlo : fixedVal bochBase (ga * gridStep) ≤ ξ)
    (hhi : ξ ≤ fixedVal bochBase (gb * gridStep)) :
    0 ≤ bochnerG ξ := by
  unfold checkOneBochSegLip at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hga0, hgab, heven⟩, hready, hpass⟩
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  set mid := ((ga + gb) / 2) * gridStep
  set hw := ((gb - ga) / 2) * gridStep
  have hmid_eq : fixedVal bochBase mid = (fixedVal bochBase (ga * gridStep) + fixedVal bochBase (gb * gridStep)) / 2 := by
    unfold fixedVal; dsimp only [mid]
    have hdiv : 2 * ((ga + gb) / 2) = ga + gb := by omega
    have hdivR : (2 : ℝ) * (((ga + gb) / 2 : Int) : ℝ) = (ga : ℝ) + (gb : ℝ) := by exact_mod_cast hdiv
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul]
    calc (((ga + gb) / 2 : Int) : ℝ) * (gridStep : ℝ) / (bochBase : ℝ)
        = (2 * (((ga + gb) / 2 : Int) : ℝ)) * (gridStep : ℝ) / (2 * (bochBase : ℝ)) := by ring
      _ = ((ga : ℝ) + (gb : ℝ)) * (gridStep : ℝ) / (2 * (bochBase : ℝ)) := by rw [hdivR]
      _ = ((ga : ℝ) * (gridStep : ℝ) / (bochBase : ℝ) + (gb : ℝ) * (gridStep : ℝ) / (bochBase : ℝ)) / 2 := by ring
  have hhw_eq : fixedVal bochBase hw = (fixedVal bochBase (gb * gridStep) - fixedVal bochBase (ga * gridStep)) / 2 := by
    unfold fixedVal; dsimp only [hw]
    have hdiv : 2 * ((gb - ga) / 2) = gb - ga := by omega
    have hdivR : (2 : ℝ) * (((gb - ga) / 2 : Int) : ℝ) = (gb : ℝ) - (ga : ℝ) := by exact_mod_cast hdiv
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul]
    calc (((gb - ga) / 2 : Int) : ℝ) * (gridStep : ℝ) / (bochBase : ℝ)
        = (2 * (((gb - ga) / 2 : Int) : ℝ)) * (gridStep : ℝ) / (2 * (bochBase : ℝ)) := by ring
      _ = ((gb : ℝ) - (ga : ℝ)) * (gridStep : ℝ) / (2 * (bochBase : ℝ)) := by rw [hdivR]
      _ = ((gb : ℝ) * (gridStep : ℝ) / (bochBase : ℝ) - (ga : ℝ) * (gridStep : ℝ) / (bochBase : ℝ)) / 2 := by ring
  have hgm := evalGIv_sound coarse mid hready
  by_cases h1st : 0 ≤ (evalGIv coarse mid).lo - ((FixedIv.point lip).mul bochBase (FixedIv.point hw)).hi
  · have hdist : |ξ - fixedVal bochBase mid| ≤ fixedVal bochBase hw := by
      rw [hmid_eq, hhw_eq, abs_le]; constructor <;> linarith
    have hcontG' : Continuous bochnerGDeriv :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bochnerGDeriv t).continuousAt
    have hmv : |bochnerG ξ - bochnerG (fixedVal bochBase mid)| ≤
        fixedVal bochBase lip * |ξ - fixedVal bochBase mid| := by
      set L := fixedVal bochBase lip
      have hmid_ge : fixedVal bochBase (ga * gridStep) ≤ fixedVal bochBase mid := by
        rw [hmid_eq]; linarith
      have hd_add : ∀ t, HasDerivAt (fun s => bochnerG s + L * s) (bochnerGDeriv t + L) t := fun t => by
        have h1 := (hasDerivAt_bochnerG t).fun_add ((hasDerivAt_id' t).const_mul L)
        convert h1 using 1; ring
      have hd_sub : ∀ t, HasDerivAt (fun s => bochnerG s - L * s) (bochnerGDeriv t - L) t := fun t => by
        have h1 := (hasDerivAt_bochnerG t).fun_sub ((hasDerivAt_id' t).const_mul L)
        convert h1 using 1; ring
      have ha0_ga := fixedVal_grid_mono ha0_le
      rcases le_total (fixedVal bochBase mid) ξ with hle | hle
      · have h1 := le_of_deriv_nonneg_ftc hle (fun t _ => hd_add t)
          (by fun_prop : Continuous (fun t => bochnerGDeriv t + L)).continuousOn
          (fun t ht => by linarith [(abs_le.mp (hlip t (le_trans ha0_ga (le_trans hmid_ge ht.1)))).1])
        have h2 := le_of_deriv_nonpos_ftc hle (fun t _ => hd_sub t)
          (by fun_prop : Continuous (fun t => bochnerGDeriv t - L)).continuousOn
          (fun t ht => by linarith [(abs_le.mp (hlip t (le_trans ha0_ga (le_trans hmid_ge ht.1)))).2])
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_le]; constructor <;> linarith
      · have h1 := le_of_deriv_nonneg_ftc hle (fun t _ => hd_add t)
          (by fun_prop : Continuous (fun t => bochnerGDeriv t + L)).continuousOn
          (fun t ht => by linarith [(abs_le.mp (hlip t (le_trans ha0_ga (le_trans hlo ht.1)))).1])
        have h2 := le_of_deriv_nonpos_ftc hle (fun t _ => hd_sub t)
          (by fun_prop : Continuous (fun t => bochnerGDeriv t - L)).continuousOn
          (fun t ht => by linarith [(abs_le.mp (hlip t (le_trans ha0_ga (le_trans hlo ht.1)))).2])
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_le]; constructor <;> linarith
    have hLnn : 0 ≤ fixedVal bochBase lip :=
      le_trans (abs_nonneg _) (hlip (fixedVal bochBase (a0g * gridStep)) (le_refl _))
    have hprod := FixedIv.mul_sound bochBase_pos (FixedIv.point_sound bochBase lip)
      (FixedIv.point_sound bochBase hw)
    have h1 := (abs_le.mp hmv).1
    have h2 : fixedVal bochBase lip * |ξ - fixedVal bochBase mid| ≤
        fixedVal bochBase ((FixedIv.point lip).mul bochBase (FixedIv.point hw)).hi :=
      le_trans (mul_le_mul_of_nonneg_left hdist hLnn) hprod.2
    have h3 : fixedVal bochBase ((FixedIv.point lip).mul bochBase (FixedIv.point hw)).hi ≤
        fixedVal bochBase (evalGIv coarse mid).lo := by
      unfold fixedVal; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : _ ≤ _)) hbr.le
    linarith [hgm.1]
  · simp only [h1st, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpass
    rcases hpass with ⟨hreadyD, hpass⟩
    have hgp := evalGDerivIv_sound coarse mid hreadyD
    set gp := evalGDerivIv coarse mid
    set gpAbs := max (-gp.lo) gp.hi
    have habs_gp : |bochnerGDeriv (fixedVal bochBase mid)| ≤ fixedVal bochBase gpAbs := by
      rw [abs_le]; unfold fixedVal
      have h1 : -((gpAbs : Int) : ℝ) ≤ (gp.lo : ℝ) := by
        have : ((-gp.lo : Int) : ℝ) ≤ (gpAbs : Int) := by exact_mod_cast le_max_left (-gp.lo) gp.hi
        rw [Int.cast_neg] at this; linarith
      have h2 : (gp.hi : ℝ) ≤ (gpAbs : Int) := by exact_mod_cast le_max_right (-gp.lo) gp.hi
      constructor
      · have := div_le_div_of_nonneg_right h1 hbr.le; rw [neg_div] at this; exact le_trans this hgp.1
      · exact le_trans hgp.2 (div_le_div_of_nonneg_right h2 hbr.le)
    have hL2nn : 0 ≤ 2 * fixedVal bochBase l2HalfLit.hi :=
      le_trans (abs_nonneg _) (abs_bochnerGDeriv2_le_two_l2Half 0)
    have hcontG2 : Continuous bochnerGDeriv2 := by
      have hzw : ∀ (xs : List (Int × Int)) (ys : List Int) (t : ℝ),
          List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * (pqRadius pq) ^ 2 * besselJ0Deriv2 (pqRadius pq * t)) xs ys =
          (xs.zip ys).map (fun p => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)) := by
        intro xs; induction xs with
        | nil => intro ys t; rfl
        | cons x xr ih =>
            intro ys t; cases ys with
            | nil => rfl
            | cons y yr =>
                change _ :: List.zipWith _ xr yr = _ :: (xr.zip yr).map _
                rw [ih yr t]
      have hrew : bochnerGDeriv2 = fun t =>
          ((List.zip pairClassesPQ cInInt).map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)).sum := by
        ext t; unfold bochnerGDeriv2; rw [hzw]
      rw [hrew]
      have hcb2 : Continuous besselJ0Deriv2 := by
        unfold besselJ0Deriv2
        refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 (2 * Real.pi))
      have hlist : ∀ L : List ((Int × Int) × Int),
          Continuous (fun t => (L.map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)).sum) := by
        intro L; induction L with
        | nil => simpa using continuous_const
        | cons p r ih =>
            have hterm : Continuous (fun t => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)) := by
              fun_prop
            simp only [List.map_cons, List.sum_cons]
            fun_prop
      exact hlist _
    have h2nd := second_order_taylor_lower_bound (a := fixedVal bochBase (ga * gridStep))
      (b := fixedVal bochBase (gb * gridStep)) (L2 := 2 * fixedVal bochBase l2HalfLit.hi)
      (le_trans hlo hhi) hL2nn hasDerivAt_bochnerG hasDerivAt_bochnerGDeriv hcontG2 abs_bochnerGDeriv2_le_two_l2Half
      ξ ⟨hlo, hhi⟩
    rw [← hmid_eq, ← hhw_eq] at h2nd
    have hhw_nn : 0 ≤ fixedVal bochBase hw := by rw [hhw_eq]; linarith
    have ht1_iv := FixedIv.mul_sound bochBase_pos (FixedIv.point_sound bochBase gpAbs)
      (FixedIv.point_sound bochBase hw)
    have hsq_hw : ((FixedIv.point hw).sqr bochBase).contains bochBase ((fixedVal bochBase hw) ^ 2) := by
      simpa [sq] using FixedIv.sqr_sound bochBase_pos (FixedIv.point_sound bochBase hw)
    have hl2_self : l2HalfLit.contains bochBase (fixedVal bochBase l2HalfLit.hi) :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by decide : l2HalfLit.lo ≤ l2HalfLit.hi)) hbr.le, le_refl _⟩
    have ht2_iv := FixedIv.mul_sound bochBase_pos hl2_self hsq_hw
    have h1 : |bochnerGDeriv (fixedVal bochBase mid)| * fixedVal bochBase hw ≤
        fixedVal bochBase ((FixedIv.point gpAbs).mul bochBase (FixedIv.point hw)).hi :=
      le_trans (mul_le_mul_of_nonneg_right habs_gp hhw_nn) ht1_iv.2
    have h2 : (2 * fixedVal bochBase l2HalfLit.hi / 2) * (fixedVal bochBase hw) ^ 2 ≤
        fixedVal bochBase (l2HalfLit.mul bochBase ((FixedIv.point hw).sqr bochBase)).hi := by
      have hsimp : 2 * fixedVal bochBase l2HalfLit.hi / 2 = fixedVal bochBase l2HalfLit.hi := by ring
      rw [hsimp]; exact ht2_iv.2
    have hsum_le : fixedVal bochBase ((FixedIv.point gpAbs).mul bochBase (FixedIv.point hw)).hi +
        fixedVal bochBase (l2HalfLit.mul bochBase ((FixedIv.point hw).sqr bochBase)).hi ≤
        fixedVal bochBase (evalGIv coarse mid).lo := by
      unfold fixedVal; rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : _ ≤ _)) hbr.le
    linarith [hgm.1, h2nd]

theorem checkBochnerSegsLip_sound (a0g lip : Int)
    (hlip : ∀ t : ℝ, fixedVal bochBase (a0g * gridStep) ≤ t → |bochnerGDeriv t| ≤ fixedVal bochBase lip) :
    ∀ (lo hi : Int) (segs : List (Int × Int)),
      checkBochnerSegsLip a0g lip lo hi segs = true →
      ∀ ξ : ℝ, fixedVal bochBase (lo * gridStep) ≤ ξ → ξ ≤ fixedVal bochBase (hi * gridStep) →
        0 ≤ bochnerG ξ
  | _, _, [], h, _, _, _ => by simp [checkBochnerSegsLip] at h
  | cur, hi, [(ga, gb)], h, ξ, hlo, hhi => by
      unfold checkBochnerSegsLip at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨ha0g, hga, hgb⟩, hc | hf⟩
      · exact checkOneBochSegLip_sound true ha0g hlip hc ξ
          (le_trans (fixedVal_grid_mono hga) hlo) (le_trans hhi (fixedVal_grid_mono hgb))
      · exact checkOneBochSegLip_sound false ha0g hlip hf ξ
          (le_trans (fixedVal_grid_mono hga) hlo) (le_trans hhi (fixedVal_grid_mono hgb))
  | cur, hi, (ga, gb) :: c :: rest, h, ξ, hlo, hhi => by
      unfold checkBochnerSegsLip at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      by_cases hle : ξ ≤ fixedVal bochBase (gb * gridStep)
      · rcases h.1.2 with hc | hf
        · exact checkOneBochSegLip_sound true h.1.1.1 hlip hc ξ (le_trans (fixedVal_grid_mono h.1.1.2) hlo) hle
        · exact checkOneBochSegLip_sound false h.1.1.1 hlip hf ξ (le_trans (fixedVal_grid_mono h.1.1.2) hlo) hle
      · exact checkBochnerSegsLip_sound a0g lip hlip gb hi (c :: rest) h.2 ξ (le_of_not_ge hle) hhi

theorem checkBochnerSegs_sound (lo hi : Int) (segs : List (Int × Int))
    (h : checkBochnerSegs lo hi segs = true) :
    ∀ ξ : ℝ, fixedVal bochBase (lo * gridStep) ≤ ξ → ξ ≤ fixedVal bochBase (hi * gridStep) →
      0 ≤ bochnerG ξ := by
  cases segs with
  | nil => simp [checkBochnerSegs] at h
  | cons p rest =>
      rcases p with ⟨ga0, gb0⟩
      unfold checkBochnerSegs checkLipReady at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨ha0_nn, ha_ok⟩, hsegs⟩
      exact checkBochnerSegsLip_sound ga0 (localLipHi (ga0 * gridStep))
        (fun t ht => abs_bochnerGDeriv_le_localLip (ga0 * gridStep) ha0_nn ha_ok t ht)
        lo hi ((ga0, gb0) :: rest) hsegs

theorem checkBochnerSegs_append_sound {lo mid hi : Int} {s1 s2 : List (Int × Int)}
    (h1 : checkBochnerSegs lo mid s1 = true) (h2 : checkBochnerSegs mid hi s2 = true)
    (ξ : ℝ) (hlo : fixedVal bochBase (lo * gridStep) ≤ ξ)
    (hhi : ξ ≤ fixedVal bochBase (hi * gridStep)) :
    0 ≤ bochnerG ξ := by
  by_cases hm : ξ ≤ fixedVal bochBase (mid * gridStep)
  · exact checkBochnerSegs_sound lo mid s1 h1 ξ hlo hm
  · exact checkBochnerSegs_sound mid hi s2 h2 ξ (le_of_not_ge hm) hhi

end C100a
