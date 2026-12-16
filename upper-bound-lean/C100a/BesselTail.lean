module

public import C100a.BesselAnchor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace C100a

noncomputable def pqRadius (pq : Int × Int) : ℝ :=
  Real.sqrt (((pq.1 : ℝ) + (pq.2 : ℝ) * Real.sqrt 33) / (radDen : ℝ))

noncomputable def bochnerG (ξ : ℝ) : ℝ :=
  (c0Int : ℝ) / (dRat : ℝ) +
  (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)) pairClassesPQ cInInt).sum

noncomputable def bochnerGDeriv (ξ : ℝ) : ℝ :=
  (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * pqRadius pq * besselJ0Deriv (pqRadius pq * ξ)) pairClassesPQ cInInt).sum

noncomputable def bochnerGDeriv2 (ξ : ℝ) : ℝ :=
  (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * (pqRadius pq) ^ 2 * besselJ0Deriv2 (pqRadius pq * ξ)) pairClassesPQ cInInt).sum

private lemma list_zipWith_eq_zip_map {α β γ : Type*} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β), List.zipWith f xs ys = (xs.zip ys).map (fun p => f p.1 p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      change f x y :: List.zipWith f xs ys = f x y :: (xs.zip ys).map (fun p => f p.1 p.2)
      rw [list_zipWith_eq_zip_map f xs ys]

private lemma getD_zipWith {α β γ : Type*} (f : α → β → γ) (d : γ) (da : α) (db : β) :
    ∀ (xs : List α) (ys : List β) (i : Nat), i < xs.length → i < ys.length →
      (List.zipWith f xs ys).getD i d = f (xs.getD i da) (ys.getD i db)
  | [], _, _, h, _ => by simp at h
  | _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, hx, hy =>
      getD_zipWith f d da db xs ys i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private lemma getD_map {α β : Type*} (f : α → β) (da : α) (db : β) :
    ∀ (xs : List α) (i : Nat), i < xs.length → (xs.map f).getD i db = f (xs.getD i da)
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => getD_map f da db xs i (Nat.lt_of_succ_lt_succ h)

private lemma hasDerivAt_list_sum {α : Type*} (L : List α) (f f' : α → ℝ → ℝ) (x : ℝ)
    (h : ∀ a ∈ L, HasDerivAt (f a) (f' a x) x) :
    HasDerivAt (fun t => (L.map fun a => f a t).sum) ((L.map fun a => f' a x).sum) x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a rest ih =>
      have ha := h a (List.mem_cons_self ..)
      have hrest := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      exact ha.add hrest

theorem hasDerivAt_bochnerG (ξ : ℝ) : HasDerivAt bochnerG (bochnerGDeriv ξ) ξ := by
  have hrew : bochnerG = fun t => (c0Int : ℝ) / (dRat : ℝ) +
      ((List.zip pairClassesPQ cInInt).map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * t)).sum := by
    ext t; unfold bochnerG; rw [list_zipWith_eq_zip_map]
  have hdrew : bochnerGDeriv ξ =
      ((List.zip pairClassesPQ cInInt).map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * pqRadius p.1 * besselJ0Deriv (pqRadius p.1 * ξ)).sum := by
    unfold bochnerGDeriv; rw [list_zipWith_eq_zip_map]
  rw [hrew, hdrew]
  have hsum := hasDerivAt_list_sum (List.zip pairClassesPQ cInInt)
    (fun p t => ((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * t))
    (fun p t => ((p.2 : ℝ) / (dRat : ℝ)) * pqRadius p.1 * besselJ0Deriv (pqRadius p.1 * t)) ξ
    (fun p _ => by
      have h1 : HasDerivAt (fun t => pqRadius p.1 * t) (pqRadius p.1) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (pqRadius p.1)
      have h2 := (hasDerivAt_besselJ0 (pqRadius p.1 * ξ)).comp ξ h1
      have h3 : HasDerivAt (fun t => ((p.2 : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius p.1 * t))
          (((p.2 : ℝ) / (dRat : ℝ)) * (besselJ0Deriv (pqRadius p.1 * ξ) * pqRadius p.1)) ξ :=
        h2.const_mul _
      convert h3 using 1; ring)
  exact hsum.const_add ((c0Int : ℝ) / (dRat : ℝ))

theorem hasDerivAt_bochnerGDeriv (ξ : ℝ) : HasDerivAt bochnerGDeriv (bochnerGDeriv2 ξ) ξ := by
  have hrew : bochnerGDeriv = fun t =>
      ((List.zip pairClassesPQ cInInt).map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * pqRadius p.1 * besselJ0Deriv (pqRadius p.1 * t)).sum := by
    ext t; unfold bochnerGDeriv; rw [list_zipWith_eq_zip_map]
  have hdrew : bochnerGDeriv2 ξ =
      ((List.zip pairClassesPQ cInInt).map fun p => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * ξ)).sum := by
    unfold bochnerGDeriv2; rw [list_zipWith_eq_zip_map]
  rw [hrew, hdrew]
  exact hasDerivAt_list_sum (List.zip pairClassesPQ cInInt)
    (fun p t => ((p.2 : ℝ) / (dRat : ℝ)) * pqRadius p.1 * besselJ0Deriv (pqRadius p.1 * t))
    (fun p t => ((p.2 : ℝ) / (dRat : ℝ)) * (pqRadius p.1) ^ 2 * besselJ0Deriv2 (pqRadius p.1 * t)) ξ
    (fun p _ => by
      have h1 : HasDerivAt (fun t => pqRadius p.1 * t) (pqRadius p.1) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (pqRadius p.1)
      have h2 := (hasDerivAt_besselJ0Deriv (pqRadius p.1 * ξ)).comp ξ h1
      have h3 : HasDerivAt (fun t => ((p.2 : ℝ) / (dRat : ℝ)) * pqRadius p.1 * besselJ0Deriv (pqRadius p.1 * t))
          ((((p.2 : ℝ) / (dRat : ℝ)) * pqRadius p.1) * (besselJ0Deriv2 (pqRadius p.1 * ξ) * pqRadius p.1)) ξ :=
        h2.const_mul _
      convert h3 using 1; ring)

def computeRadIvs : List FixedIv :=
  let s33 := (FixedIv.ofInt bochBase 33).sqrtNonneg bochBase
  pairClassesPQ.map fun pq =>
    ((((FixedIv.ofInt bochBase pq.1).add ((FixedIv.ofInt bochBase pq.2).mul bochBase s33)).divNat radDen)).sqrtNonneg bochBase

def computeCInIvs : List FixedIv := cInInt.map fun c => FixedIv.ofRat bochBase c dRat
def computeCrIvs : List FixedIv := List.zipWith (FixedIv.mul bochBase) computeCInIvs computeRadIvs

theorem tables_eq :
    computeRadIvs = radIvLits ∧ computeCInIvs = cInIvLits ∧ computeCrIvs = crIvLits ∧
    FixedIv.ofRat bochBase c0Int dRat = c0IvLit ∧
    FixedIv.ofRat bochBase 7980 10000 = mBoundLit ∧
    FixedIv.ofRat bochBase 283 200 = c283Lit := by
  decide +kernel

theorem radIvLits_nonneg_inside :
    let s33 := (FixedIv.ofInt bochBase 33).sqrtNonneg bochBase
    pairClassesPQ.all (fun pq =>
      decide (0 ≤ (((FixedIv.ofInt bochBase pq.1).add ((FixedIv.ofInt bochBase pq.2).mul bochBase s33)).divNat radDen).lo)) = true := by
  decide +kernel

lemma abs_besselJ0_le_one (x : ℝ) : |besselJ0 x| ≤ 1 := by
  rw [← besselJ0Int_eq_besselJ0]
  unfold besselJ0Int
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hle : |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)| ≤
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs h2pi) ?_
    refine intervalIntegral.integral_mono_on h2pi
      ((Continuous.abs (by fun_prop)).intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ => Real.abs_cos_le_one _
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ)|
      ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := by field_simp [Real.pi_ne_zero]

private def tailTerm (ri ci : FixedIv) : FixedIv :=
  let ac := max (-ci.lo) ci.hi
  let z := ri.mul bochBase (FixedIv.ofInt bochBase 610)
  if 30 * (bochBase : Int) ≤ z.lo then
    ((FixedIv.point ac).mul bochBase mBoundLit).mul bochBase ((z.sqrtNonneg bochBase).invPos bochBase)
  else FixedIv.point ac

theorem bochner_tail_nonneg : ∀ ξ : ℝ, (610 : ℝ) ≤ ξ → 0 ≤ bochnerG ξ := by
  intro ξ hξ
  have hM0 : (0 : ℝ) ≤ (7980 : ℝ) / 10000 := by norm_num
  have hs33 : ((FixedIv.ofInt bochBase 33).sqrtNonneg bochBase).contains bochBase (Real.sqrt 33) :=
    FixedIv.sqrtNonneg_sound bochBase_pos (by decide) (by simpa using FixedIv.ofInt_sound bochBase_pos 33)
  have hrad_sound : ∀ i < 108,
      (radIvLits.getD i ⟨0, 0⟩).contains bochBase (pqRadius (pairClassesPQ.getD i (0, 0))) := by
    intro i hi
    rw [← tables_eq.1]
    have hlen : pairClassesPQ.length = 108 := by decide
    have hget : (computeRadIvs.getD i ⟨0, 0⟩) =
        let s33 := (FixedIv.ofInt bochBase 33).sqrtNonneg bochBase
        let pq := pairClassesPQ.getD i (0, 0)
        ((((FixedIv.ofInt bochBase pq.1).add ((FixedIv.ofInt bochBase pq.2).mul bochBase s33)).divNat radDen)).sqrtNonneg bochBase := by
      simp [computeRadIvs, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < pairClassesPQ.length)]
    rw [hget]
    set pq := pairClassesPQ.getD i (0, 0)
    have hmem : pq ∈ pairClassesPQ := by
      have : pq = pairClassesPQ[i]'(by omega) := by
        simp [pq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < pairClassesPQ.length)]
      rw [this]; exact List.getElem_mem _
    have hnn := of_decide_eq_true (List.all_eq_true.mp radIvLits_nonneg_inside pq hmem)
    have hval : ((((FixedIv.ofInt bochBase pq.1).add ((FixedIv.ofInt bochBase pq.2).mul bochBase
        ((FixedIv.ofInt bochBase 33).sqrtNonneg bochBase))).divNat radDen)).contains bochBase
        (((pq.1 : ℝ) + (pq.2 : ℝ) * Real.sqrt 33) / (radDen : ℝ)) :=
      FixedIv.divNat_sound bochBase_pos (by decide)
        (FixedIv.add_sound (FixedIv.ofInt_sound bochBase_pos pq.1)
          (FixedIv.mul_sound bochBase_pos (FixedIv.ofInt_sound bochBase_pos pq.2) hs33))
    exact FixedIv.sqrtNonneg_sound bochBase_pos hnn hval
  have htail_chk :
      let ts := (List.zipWith tailTerm radIvLits cInIvLits).foldl FixedIv.add (FixedIv.ofInt bochBase 0)
      (radIvLits.all fun ri =>
        let z := ri.mul bochBase (FixedIv.ofInt bochBase 610)
        decide (0 ≤ z.lo ∧ (30 * (bochBase : Int) ≤ z.lo → 0 < (z.sqrtNonneg bochBase).lo))) &&
      decide (ts.hi ≤ c0IvLit.lo) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail_chk
  rcases htail_chk with ⟨hall_z, hsum_le⟩
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have hc0_lo : fixedVal bochBase c0IvLit.lo ≤ (c0Int : ℝ) / (dRat : ℝ) := by
    rw [← tables_eq.2.2.2.1]
    exact (FixedIv.ofRat_sound bochBase_pos c0Int (q := dRat) (by decide)).1
  have hsum_bd :
      -((List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)) pairClassesPQ cInInt).sum) ≤
      fixedVal bochBase
        ((List.zipWith tailTerm radIvLits cInIvLits).foldl FixedIv.add (FixedIv.ofInt bochBase 0)).hi := by
    have hfold : ∀ (L : List FixedIv) (acc : FixedIv),
        (L.foldl FixedIv.add acc).hi = acc.hi + (L.map FixedIv.hi).sum := by
      intro L
      induction L with
      | nil => intro acc; simp
      | cons a rest ih =>
          intro acc
          rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
          simp [FixedIv.add]; omega
    rw [hfold]
    have h0hi : (FixedIv.ofInt bochBase 0).hi = 0 := by decide
    rw [h0hi, zero_add]
    have hzip_len1 : (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)) pairClassesPQ cInInt).length = 108 := by
      simp [pairClassesPQ, cInInt]
    have hzip_len2 : (List.zipWith tailTerm radIvLits cInIvLits).length = 108 := by
      simp [radIvLits, cInIvLits]
    have hneg_sum : ∀ (xs : List ℝ) (ys : List Int), xs.length = ys.length →
        (∀ i < xs.length, -xs.getD i 0 ≤ fixedVal bochBase (ys.getD i 0)) →
        -(xs.sum) ≤ fixedVal bochBase ys.sum := by
      intro xs
      induction xs with
      | nil => intro ys hl _; cases ys with | nil => simp [fixedVal] | cons _ _ => simp at hl
      | cons x xr ih =>
          intro ys hl hpt
          cases ys with
          | nil => simp at hl
          | cons y yr =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
              have h0 : -x ≤ fixedVal bochBase y := by simpa using hpt 0 (by simp)
              have hr := ih yr hl (fun i hi => by
                have := hpt (i + 1) (by simp; omega)
                simpa using this)
              simp only [List.sum_cons]
              unfold fixedVal at h0 hr ⊢
              rw [Int.cast_add, add_div]; linarith
    refine hneg_sum _ _ (by rw [List.length_map, hzip_len1, hzip_len2]) fun i hi => ?_
    rw [hzip_len1] at hi
    set pq := pairClassesPQ.getD i (0, 0)
    set c := cInInt.getD i 0
    set ri := radIvLits.getD i ⟨0, 0⟩
    set ci := cInIvLits.getD i ⟨0, 0⟩
    have hl1 : pairClassesPQ.length = 108 := by decide
    have hl2 : cInInt.length = 108 := by decide
    have hl3 : radIvLits.length = 108 := by decide
    have hl4 : cInIvLits.length = 108 := by decide
    have hget1 : (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)) pairClassesPQ cInInt).getD i 0 =
        ((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ) :=
      getD_zipWith _ 0 (0, 0) 0 pairClassesPQ cInInt i (by omega) (by omega)
    have hget2 : ((List.zipWith tailTerm radIvLits cInIvLits).map FixedIv.hi).getD i 0 =
        (tailTerm ri ci).hi := by
      rw [getD_map FixedIv.hi (⟨0, 0⟩ : FixedIv) 0 _ i (by rw [hzip_len2]; exact hi),
        getD_zipWith tailTerm (⟨0, 0⟩ : FixedIv) (⟨0, 0⟩ : FixedIv) (⟨0, 0⟩ : FixedIv) radIvLits cInIvLits i (by omega) (by omega)]
    rw [hget1, hget2]
    have hri := hrad_sound i hi
    have hci : ci.contains bochBase ((c : ℝ) / (dRat : ℝ)) := by
      have hceq : ci = FixedIv.ofRat bochBase c dRat := by
        dsimp only [ci, c]; rw [← tables_eq.2.1]
        simp [computeCInIvs, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : i < cInInt.length)]
      rw [hceq]
      exact FixedIv.ofRat_sound bochBase_pos c (q := dRat) (by decide)
    have hri_mem : ri ∈ radIvLits := by
      have : ri = radIvLits[i]'(by omega) := by
        simp [ri, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < radIvLits.length)]
      rw [this]; exact List.getElem_mem _
    have hzi := of_decide_eq_true (List.all_eq_true.mp hall_z ri hri_mem)
    have hz610 : (ri.mul bochBase (FixedIv.ofInt bochBase 610)).contains bochBase (pqRadius pq * 610) :=
      FixedIv.mul_sound bochBase_pos hri (by simpa using FixedIv.ofInt_sound bochBase_pos 610)
    have habs_c : |(c : ℝ) / (dRat : ℝ)| ≤ fixedVal bochBase (max (-ci.lo) ci.hi) := by
      rw [abs_le]; unfold fixedVal
      have h1 : -((max (-ci.lo) ci.hi : Int) : ℝ) ≤ (ci.lo : ℝ) := by
        have : -ci.lo ≤ max (-ci.lo) ci.hi := le_max_left _ _
        have : ((-ci.lo : Int) : ℝ) ≤ (max (-ci.lo) ci.hi : Int) := by exact_mod_cast this
        rw [Int.cast_neg] at this; linarith
      have h2 : (ci.hi : ℝ) ≤ (max (-ci.lo) ci.hi : Int) := by exact_mod_cast le_max_right (-ci.lo) ci.hi
      constructor
      · have := div_le_div_of_nonneg_right h1 hbr.le
        rw [neg_div] at this; exact le_trans this hci.1
      · exact le_trans hci.2 (div_le_div_of_nonneg_right h2 hbr.le)
    unfold tailTerm
    dsimp only []
    split_ifs with hz30
    · have hz_ge30 : (30 : ℝ) ≤ pqRadius pq * 610 := by
        have h1 : (30 : ℝ) ≤ fixedVal bochBase (ri.mul bochBase (FixedIv.ofInt bochBase 610)).lo := by
          unfold fixedVal; rw [le_div_iff₀ hbr]; exact_mod_cast hz30
        exact le_trans h1 hz610.1
      have hrad_nn : 0 ≤ pqRadius pq := Real.sqrt_nonneg _
      have hzx_ge : pqRadius pq * 610 ≤ pqRadius pq * ξ := mul_le_mul_of_nonneg_left hξ hrad_nn
      have hj0_bd : |besselJ0 (pqRadius pq * ξ)| ≤ ((7980 : ℝ) / 10000) / Real.sqrt (pqRadius pq * 610) := by
        have h1 := abs_besselJ0_le_of_U (by norm_num : (0 : ℝ) < 30) (le_trans hz_ge30 hzx_ge) hM0 lyapunovU_30_le
        have hsq_le : Real.sqrt (pqRadius pq * 610) ≤ Real.sqrt (pqRadius pq * ξ) := Real.sqrt_le_sqrt hzx_ge
        have hsq_pos : 0 < Real.sqrt (pqRadius pq * 610) := Real.sqrt_pos.mpr (by linarith)
        exact le_trans h1 (div_le_div_of_nonneg_left hM0 hsq_pos hsq_le)
      have hterm_le : -(((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)) ≤
          fixedVal bochBase (max (-ci.lo) ci.hi) * ((7980 : ℝ) / 10000) * (Real.sqrt (pqRadius pq * 610))⁻¹ := by
        have h1 : -(((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)) ≤ |((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)| :=
          neg_le_abs _
        rw [abs_mul] at h1
        have h2 := mul_le_mul habs_c hj0_bd (abs_nonneg _) (le_trans (abs_nonneg _) habs_c)
        have h2' : fixedVal bochBase (max (-ci.lo) ci.hi) * (((7980 : ℝ) / 10000) / Real.sqrt (pqRadius pq * 610)) =
            fixedVal bochBase (max (-ci.lo) ci.hi) * ((7980 : ℝ) / 10000) * (Real.sqrt (pqRadius pq * 610))⁻¹ := by
          ring
        exact le_trans h1 (h2.trans_eq h2')
      have hm_iv : mBoundLit.contains bochBase ((7980 : ℝ) / 10000) := by
        rw [← tables_eq.2.2.2.2.1]; exact FixedIv.ofRat_sound bochBase_pos 7980 (q := 10000) (by decide)
      have hsq_iv := FixedIv.sqrtNonneg_sound bochBase_pos hzi.1 hz610
      have hinv_iv := FixedIv.invPos_sound bochBase_pos (hzi.2 hz30) hsq_iv
      have hprod_iv := FixedIv.mul_sound bochBase_pos
        (FixedIv.mul_sound bochBase_pos (FixedIv.point_sound bochBase (max (-ci.lo) ci.hi)) hm_iv) hinv_iv
      exact le_trans hterm_le hprod_iv.2
    · have h1 : -(((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)) ≤ |((c : ℝ) / (dRat : ℝ)) * besselJ0 (pqRadius pq * ξ)| :=
        neg_le_abs _
      rw [abs_mul] at h1
      have h2 : |(c : ℝ) / (dRat : ℝ)| * |besselJ0 (pqRadius pq * ξ)| ≤ |(c : ℝ) / (dRat : ℝ)| := by
        simpa using mul_le_mul_of_nonneg_left (abs_besselJ0_le_one (pqRadius pq * ξ)) (abs_nonneg ((c : ℝ) / (dRat : ℝ)))
      simpa [FixedIv.point] using le_trans (le_trans h1 h2) habs_c
  have hts_le : fixedVal bochBase
      ((List.zipWith tailTerm radIvLits cInIvLits).foldl FixedIv.add (FixedIv.ofInt bochBase 0)).hi ≤
      fixedVal bochBase c0IvLit.lo := by
    unfold fixedVal
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsum_le) hbr.le
  unfold bochnerG
  linarith

end C100a
