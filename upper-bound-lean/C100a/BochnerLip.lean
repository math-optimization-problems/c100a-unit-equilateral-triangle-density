module

public import C100a.BesselSegCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open Set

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

private lemma getD_zip {α β : Type*} (da : α) (db : β) :
    ∀ (xs : List α) (ys : List β) (i : Nat), i < xs.length → i < ys.length →
      (List.zip xs ys).getD i (da, db) = (xs.getD i da, ys.getD i db)
  | [], _, _, h, _ => by simp at h
  | _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, hx, hy =>
      getD_zip da db xs ys i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

theorem rad_cIn_cr_sound :
    (∀ i < 108, (radIvLits.getD i ⟨0, 0⟩).contains bochBase (pqRadius (pairClassesPQ.getD i (0, 0)))) ∧
    (∀ i < 108, (cInIvLits.getD i ⟨0, 0⟩).contains bochBase ((cInInt.getD i 0 : ℝ) / (dRat : ℝ))) ∧
    (∀ i < 108, (crIvLits.getD i ⟨0, 0⟩).contains bochBase
      (((cInInt.getD i 0 : ℝ) / (dRat : ℝ)) * pqRadius (pairClassesPQ.getD i (0, 0)))) := by
  have hs33 : ((FixedIv.ofInt bochBase 33).sqrtNonneg bochBase).contains bochBase (Real.sqrt 33) :=
    FixedIv.sqrtNonneg_sound bochBase_pos (by decide) (by simpa using FixedIv.ofInt_sound bochBase_pos 33)
  have hlenPQ : pairClassesPQ.length = 108 := by decide
  have hlenC : cInInt.length = 108 := by decide
  have hrad : ∀ i < 108, (radIvLits.getD i ⟨0, 0⟩).contains bochBase (pqRadius (pairClassesPQ.getD i (0, 0))) := by
    intro i hi
    rw [← tables_eq.1]
    have hget : computeRadIvs.getD i ⟨0, 0⟩ =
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
    exact FixedIv.sqrtNonneg_sound bochBase_pos hnn
      (FixedIv.divNat_sound bochBase_pos (by decide)
        (FixedIv.add_sound (FixedIv.ofInt_sound bochBase_pos pq.1)
          (FixedIv.mul_sound bochBase_pos (FixedIv.ofInt_sound bochBase_pos pq.2) hs33)))
  have hcIn : ∀ i < 108, (cInIvLits.getD i ⟨0, 0⟩).contains bochBase ((cInInt.getD i 0 : ℝ) / (dRat : ℝ)) := by
    intro i hi
    rw [← tables_eq.2.1]
    have hget : computeCInIvs.getD i ⟨0, 0⟩ = FixedIv.ofRat bochBase (cInInt.getD i 0) dRat := by
      simp [computeCInIvs, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < cInInt.length)]
    rw [hget]
    exact FixedIv.ofRat_sound bochBase_pos _ (q := dRat) (by decide)
  have hcr : ∀ i < 108, (crIvLits.getD i ⟨0, 0⟩).contains bochBase
      (((cInInt.getD i 0 : ℝ) / (dRat : ℝ)) * pqRadius (pairClassesPQ.getD i (0, 0))) := by
    intro i hi
    rw [← tables_eq.2.2.1]
    have hlen1 : computeCInIvs.length = 108 := by rw [tables_eq.2.1]; decide
    have hlen2 : computeRadIvs.length = 108 := by rw [tables_eq.1]; decide
    have hget : computeCrIvs.getD i ⟨0, 0⟩ =
        (computeCInIvs.getD i ⟨0, 0⟩).mul bochBase (computeRadIvs.getD i ⟨0, 0⟩) :=
      getD_zipWith (FixedIv.mul bochBase) (⟨0, 0⟩ : FixedIv) (⟨0, 0⟩ : FixedIv) (⟨0, 0⟩ : FixedIv)
        computeCInIvs computeRadIvs i (by omega) (by omega)
    rw [hget, tables_eq.1, tables_eq.2.1]
    exact FixedIv.mul_sound bochBase_pos (hcIn i hi) (hrad i hi)
  exact ⟨hrad, hcIn, hcr⟩

theorem foldl_add_sound {α : Type*} (L : List α) (fIv : α → FixedIv) (fR : α → ℝ)
    (initIv : FixedIv) (initR : ℝ)
    (hinit : initIv.contains bochBase initR)
    (hstep : ∀ a ∈ L, (fIv a).contains bochBase (fR a)) :
    (L.foldl (fun acc a => acc.add (fIv a)) initIv).contains bochBase (initR + (L.map fR).sum) := by
  induction L generalizing initIv initR with
  | nil => simpa using hinit
  | cons a rest ih =>
      have ha := hstep a (List.mem_cons_self ..)
      have hrest := ih (initIv.add (fIv a)) (initR + fR a) (FixedIv.add_sound hinit ha)
        (fun b hb => hstep b (List.mem_cons_of_mem _ hb))
      simpa [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using hrest

theorem evalGIv_sound (coarse : Bool) (xiInt : Int)
    (hready : radIvLits.all (fun ri => checkZReadyVal coarse (ri.mul bochBase (FixedIv.point xiInt))) = true) :
    (evalGIv coarse xiInt).contains bochBase (bochnerG (fixedVal bochBase xiInt)) := by
  have htab := rad_cIn_cr_sound
  have hc0 : c0IvLit.contains bochBase ((c0Int : ℝ) / (dRat : ℝ)) := by
    rw [← tables_eq.2.2.2.1]; exact FixedIv.ofRat_sound bochBase_pos c0Int (q := dRat) (by decide)
  have hzip_eq : ∀ (f : FixedIv × FixedIv → FixedIv) (g : Int × Int → Int → ℝ),
      (∀ i < 108, (f (radIvLits.getD i ⟨0, 0⟩, cInIvLits.getD i ⟨0, 0⟩)).contains bochBase
        (g (pairClassesPQ.getD i (0, 0)) (cInInt.getD i 0))) →
      ((List.zip radIvLits cInIvLits).foldl (fun acc p => acc.add (f p)) c0IvLit).contains bochBase
        ((c0Int : ℝ) / (dRat : ℝ) + (List.zipWith g pairClassesPQ cInInt).sum) := by
    intro f g hpt
    have hl : (List.zip radIvLits cInIvLits).length = 108 := by decide
    have hidx : List.zip radIvLits cInIvLits =
        (List.range 108).map (fun i => (radIvLits.getD i ⟨0, 0⟩, cInIvLits.getD i ⟨0, 0⟩)) := by
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      have hiN : i < 108 := by simpa using h2
      have hlr : radIvLits.length = 108 := by decide
      have hlc : cInIvLits.length = 108 := by decide
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < radIvLits.length),
        List.getElem?_eq_getElem (by omega : i < cInIvLits.length)]
    have hidx2 : List.zipWith g pairClassesPQ cInInt =
        (List.range 108).map (fun i => g (pairClassesPQ.getD i (0, 0)) (cInInt.getD i 0)) := by
      have hlp : pairClassesPQ.length = 108 := by decide
      have hlc : cInInt.length = 108 := by decide
      apply List.ext_getElem (by simp [hlp, hlc])
      intro i h1 h2
      have hiN : i < 108 := by simpa using h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < pairClassesPQ.length),
        List.getElem?_eq_getElem (by omega : i < cInInt.length)]
    rw [hidx, hidx2, List.foldl_map]
    exact foldl_add_sound (List.range 108)
      (fun i => f (radIvLits.getD i ⟨0, 0⟩, cInIvLits.getD i ⟨0, 0⟩))
      (fun i => g (pairClassesPQ.getD i (0, 0)) (cInInt.getD i 0))
      c0IvLit ((c0Int : ℝ) / (dRat : ℝ)) hc0
      (fun i hi => hpt i (List.mem_range.mp hi))
  unfold evalGIv bochnerG
  refine hzip_eq _ _ fun i hi => ?_
  have hlr : radIvLits.length = 108 := by decide
  have hmem : radIvLits.getD i ⟨0, 0⟩ ∈ radIvLits := by
    have : radIvLits.getD i ⟨0, 0⟩ = radIvLits[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < radIvLits.length)]
    rw [this]; exact List.getElem_mem _
  have hok := List.all_eq_true.mp hready _ hmem
  have hz := FixedIv.mul_sound bochBase_pos (htab.1 i hi) (FixedIv.point_sound bochBase xiInt)
  exact FixedIv.mul_sound bochBase_pos (htab.2.1 i hi) (j0EvalIv_sound hok hz)

theorem evalGDerivIv_sound (coarse : Bool) (xiInt : Int)
    (hready : radIvLits.all (fun ri => checkZReadyDeriv coarse (ri.mul bochBase (FixedIv.point xiInt))) = true) :
    (evalGDerivIv coarse xiInt).contains bochBase (bochnerGDeriv (fixedVal bochBase xiInt)) := by
  have htab := rad_cIn_cr_sound
  have h0 : (FixedIv.ofInt bochBase 0).contains bochBase (0 : ℝ) := by
    simpa using FixedIv.ofInt_sound bochBase_pos 0
  have hlr : radIvLits.length = 108 := by decide
  have hlcr : crIvLits.length = 108 := by decide
  have hlp : pairClassesPQ.length = 108 := by decide
  have hlc : cInInt.length = 108 := by decide
  have hidx : List.zip radIvLits crIvLits =
      (List.range 108).map (fun i => (radIvLits.getD i ⟨0, 0⟩, crIvLits.getD i ⟨0, 0⟩)) := by
    apply List.ext_getElem (by simp [hlr, hlcr])
    intro i h1 h2
    have hiN : i < 108 := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < radIvLits.length),
      List.getElem?_eq_getElem (by omega : i < crIvLits.length)]
  have hidx2 : List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * pqRadius pq * besselJ0Deriv (pqRadius pq * fixedVal bochBase xiInt)) pairClassesPQ cInInt =
      (List.range 108).map (fun i => ((cInInt.getD i 0 : ℝ) / (dRat : ℝ)) * pqRadius (pairClassesPQ.getD i (0, 0)) *
        besselJ0Deriv (pqRadius (pairClassesPQ.getD i (0, 0)) * fixedVal bochBase xiInt)) := by
    apply List.ext_getElem (by simp [hlp, hlc])
    intro i h1 h2
    have hiN : i < 108 := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < pairClassesPQ.length),
      List.getElem?_eq_getElem (by omega : i < cInInt.length)]
  unfold evalGDerivIv bochnerGDeriv
  rw [hidx, hidx2, List.foldl_map]
  have hres := foldl_add_sound (List.range 108)
    (fun i => (crIvLits.getD i ⟨0, 0⟩).mul bochBase (j0DerivEvalIv coarse ((radIvLits.getD i ⟨0, 0⟩).mul bochBase (FixedIv.point xiInt))))
    (fun i => ((cInInt.getD i 0 : ℝ) / (dRat : ℝ)) * pqRadius (pairClassesPQ.getD i (0, 0)) *
      besselJ0Deriv (pqRadius (pairClassesPQ.getD i (0, 0)) * fixedVal bochBase xiInt))
    (FixedIv.ofInt bochBase 0) 0 h0 (fun i hi => by
      have hiN := List.mem_range.mp hi
      have hmem : radIvLits.getD i ⟨0, 0⟩ ∈ radIvLits := by
        have : radIvLits.getD i ⟨0, 0⟩ = radIvLits[i]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < radIvLits.length)]
        rw [this]; exact List.getElem_mem _
      have hok := List.all_eq_true.mp hready _ hmem
      have hz := FixedIv.mul_sound bochBase_pos (htab.1 i hiN) (FixedIv.point_sound bochBase xiInt)
      exact FixedIv.mul_sound bochBase_pos (htab.2.2 i hiN) (j0DerivEvalIv_sound hok hz))
  simpa using hres

theorem abs_bochnerGDeriv_le_localLip (aInt : Int) (_ha0 : 0 ≤ aInt)
    (ha_ok : radIvLits.all (fun ri =>
      let za := ri.mul bochBase (FixedIv.point aInt)
      decide (0 ≤ za.lo) &&
      (if 30 * (bochBase : Int) ≤ za.lo then decide (0 < (za.sqrtNonneg bochBase).lo) else true)) = true)
    (t : ℝ) (ht : fixedVal bochBase aInt ≤ t) :
    |bochnerGDeriv t| ≤ fixedVal bochBase (localLipHi aInt) := by
  have htab := rad_cIn_cr_sound
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have hM0 : (0 : ℝ) ≤ (7980 : ℝ) / 10000 := by norm_num
  have hlr : radIvLits.length = 108 := by decide
  have hlcr : crIvLits.length = 108 := by decide
  have hlp : pairClassesPQ.length = 108 := by decide
  have hlc : cInInt.length = 108 := by decide
  have hfold_hi : ∀ (L : List (FixedIv × FixedIv)) (f : FixedIv × FixedIv → FixedIv) (acc : FixedIv),
      (L.foldl (fun a p => a.add (f p)) acc).hi = acc.hi + (L.map (fun p => (f p).hi)).sum := by
    intro L f; induction L with
    | nil => intro acc; simp
    | cons x r ih => intro acc; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; simp [FixedIv.add]; omega
  unfold localLipHi bochnerGDeriv
  rw [hfold_hi]
  have h0hi : (FixedIv.ofInt bochBase 0).hi = 0 := by decide
  rw [h0hi, zero_add]
  have habs_sum : ∀ (xs : List ℝ) (ys : List Int), xs.length = ys.length →
      (∀ i < xs.length, |xs.getD i 0| ≤ fixedVal bochBase (ys.getD i 0)) →
      |xs.sum| ≤ fixedVal bochBase ys.sum := by
    intro xs; induction xs with
    | nil => intro ys hl _; cases ys with | nil => simp [fixedVal] | cons _ _ => simp at hl
    | cons x xr ih =>
        intro ys hl hpt
        cases ys with
        | nil => simp at hl
        | cons y yr =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
            have h0 : |x| ≤ fixedVal bochBase y := by simpa using hpt 0 (by simp)
            have hr := ih yr hl (fun i hi => by simpa using hpt (i + 1) (by simp; omega))
            simp only [List.sum_cons]
            have htri := abs_add_le x xr.sum
            unfold fixedVal at h0 hr ⊢; rw [Int.cast_add, add_div]; linarith
  refine habs_sum _ _ (by simp [hlp, hlc, hlr, hlcr]) fun i hi => ?_
  have hiN : i < 108 := by simp [hlp, hlc] at hi; exact hi
  set pq := pairClassesPQ.getD i (0, 0)
  set c := cInInt.getD i 0
  set ri := radIvLits.getD i ⟨0, 0⟩
  set cri := crIvLits.getD i ⟨0, 0⟩
  have hget1 : (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * pqRadius pq * besselJ0Deriv (pqRadius pq * t))
      pairClassesPQ cInInt).getD i 0 =
      ((c : ℝ) / (dRat : ℝ)) * pqRadius pq * besselJ0Deriv (pqRadius pq * t) :=
    getD_zipWith _ 0 (0, 0) 0 pairClassesPQ cInInt i (by omega) (by omega)
  have hget2 : ((List.zip radIvLits crIvLits).map (fun p =>
      let acr := max (-p.2.lo) p.2.hi
      let zIv := p.1.mul bochBase (FixedIv.point aInt)
      let ub : Int :=
        if 30 * (bochBase : Int) ≤ zIv.lo then
          let inv2z := (zIv.invPos bochBase).divNat 2
          let j1b := ((FixedIv.ofInt bochBase 1).add inv2z).mul bochBase
            (mBoundLit.mul bochBase ((zIv.sqrtNonneg bochBase).invPos bochBase))
          min (bochBase : Int) j1b.hi
        else (bochBase : Int)
      ((FixedIv.point acr).mul bochBase (FixedIv.point ub)).hi)).getD i 0 =
      let acr := max (-cri.lo) cri.hi
      let zIv := ri.mul bochBase (FixedIv.point aInt)
      let ub : Int :=
        if 30 * (bochBase : Int) ≤ zIv.lo then
          let inv2z := (zIv.invPos bochBase).divNat 2
          let j1b := ((FixedIv.ofInt bochBase 1).add inv2z).mul bochBase
            (mBoundLit.mul bochBase ((zIv.sqrtNonneg bochBase).invPos bochBase))
          min (bochBase : Int) j1b.hi
        else (bochBase : Int)
      ((FixedIv.point acr).mul bochBase (FixedIv.point ub)).hi := by
    rw [getD_map _ ((⟨0, 0⟩ : FixedIv), (⟨0, 0⟩ : FixedIv)) 0 _ i (by simp [hlr, hlcr]; omega),
      getD_zip (⟨0, 0⟩ : FixedIv) (⟨0, 0⟩ : FixedIv) radIvLits crIvLits i (by omega) (by omega)]
  rw [hget1, hget2]
  have hcri := htab.2.2 i hiN
  have habs_cr : |((c : ℝ) / (dRat : ℝ)) * pqRadius pq| ≤ fixedVal bochBase (max (-cri.lo) cri.hi) := by
    rw [abs_le]; unfold fixedVal
    have h1 : -((max (-cri.lo) cri.hi : Int) : ℝ) ≤ (cri.lo : ℝ) := by
      have : ((-cri.lo : Int) : ℝ) ≤ (max (-cri.lo) cri.hi : Int) := by exact_mod_cast le_max_left (-cri.lo) cri.hi
      rw [Int.cast_neg] at this; linarith
    have h2 : (cri.hi : ℝ) ≤ (max (-cri.lo) cri.hi : Int) := by exact_mod_cast le_max_right (-cri.lo) cri.hi
    constructor
    · have := div_le_div_of_nonneg_right h1 hbr.le; rw [neg_div] at this; exact le_trans this hcri.1
    · exact le_trans hcri.2 (div_le_div_of_nonneg_right h2 hbr.le)
  set zIv := ri.mul bochBase (FixedIv.point aInt)
  have hri_mem : ri ∈ radIvLits := by
    have : ri = radIvLits[i]'(by omega) := by
      simp [ri, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < radIvLits.length)]
    rw [this]; exact List.getElem_mem _
  have hza_ok := List.all_eq_true.mp ha_ok ri hri_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hza_ok
  let ub : Int := if 30 * (bochBase : Int) ≤ zIv.lo then
      let inv2z := (zIv.invPos bochBase).divNat 2
      let j1b := ((FixedIv.ofInt bochBase 1).add inv2z).mul bochBase
        (mBoundLit.mul bochBase ((zIv.sqrtNonneg bochBase).invPos bochBase))
      min (bochBase : Int) j1b.hi
    else (bochBase : Int)
  have hj1_bd : |besselJ0Deriv (pqRadius pq * t)| ≤ fixedVal bochBase ub := by
    dsimp only [ub]
    split_ifs with h30
    · have hsq_pos : 0 < (zIv.sqrtNonneg bochBase).lo := by
        have := hza_ok.2; simp only [zIv, h30, ↓reduceIte, decide_eq_true_eq] at this; exact this
      have hza := FixedIv.mul_sound bochBase_pos (htab.1 i hiN) (FixedIv.point_sound bochBase aInt)
      have hz_ge30 : (30 : ℝ) ≤ pqRadius pq * fixedVal bochBase aInt := by
        have h1 : (30 : ℝ) ≤ fixedVal bochBase zIv.lo := by unfold fixedVal; rw [le_div_iff₀ hbr]; exact_mod_cast h30
        exact le_trans h1 hza.1
      have hzt_ge : pqRadius pq * fixedVal bochBase aInt ≤ pqRadius pq * t :=
        mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)
      have hz_pos : 0 < pqRadius pq * fixedVal bochBase aInt := by linarith
      have h1 := abs_besselJ0Deriv_le_of_U (by norm_num : (0 : ℝ) < 30) (le_trans hz_ge30 hzt_ge) hM0 lyapunovU_30_le
      have hmono : (1 + 1 / (2 * (pqRadius pq * t))) * (((7980 : ℝ) / 10000) / Real.sqrt (pqRadius pq * t)) ≤
          (1 + 1 / (2 * (pqRadius pq * fixedVal bochBase aInt))) *
            (((7980 : ℝ) / 10000) / Real.sqrt (pqRadius pq * fixedVal bochBase aInt)) := by
        have hinv_le : 1 / (2 * (pqRadius pq * t)) ≤ 1 / (2 * (pqRadius pq * fixedVal bochBase aInt)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hsq_le : ((7980 : ℝ) / 10000) / Real.sqrt (pqRadius pq * t) ≤
            ((7980 : ℝ) / 10000) / Real.sqrt (pqRadius pq * fixedVal bochBase aInt) :=
          div_le_div_of_nonneg_left hM0 (Real.sqrt_pos.mpr hz_pos) (Real.sqrt_le_sqrt hzt_ge)
        exact mul_le_mul (by linarith) hsq_le (by positivity) (by positivity)
      have hzlo_pos : 0 < zIv.lo := by
        have hbp : 0 < (bochBase : Int) := by exact_mod_cast bochBase_pos
        omega
      have hinv2z : ((zIv.invPos bochBase).divNat 2).contains bochBase (1 / (2 * (pqRadius pq * fixedVal bochBase aInt))) := by
        have h2 := FixedIv.divNat_sound bochBase_pos (by decide : 0 < 2) (FixedIv.invPos_sound bochBase_pos hzlo_pos hza)
        convert h2 using 1; simp only [Nat.cast_ofNat, div_eq_mul_inv, mul_inv]; ring
      have hm_iv : mBoundLit.contains bochBase ((7980 : ℝ) / 10000) := by
        rw [← tables_eq.2.2.2.2.1]; exact FixedIv.ofRat_sound bochBase_pos 7980 (q := 10000) (by decide)
      have hsq_iv := FixedIv.sqrtNonneg_sound bochBase_pos hza_ok.1 hza
      have hinvsq := FixedIv.invPos_sound bochBase_pos hsq_pos hsq_iv
      have hj1b_iv := FixedIv.mul_sound bochBase_pos
        (FixedIv.add_sound (by simpa using FixedIv.ofInt_sound bochBase_pos 1) hinv2z)
        (FixedIv.mul_sound bochBase_pos hm_iv hinvsq)
      have hle_j1b : |besselJ0Deriv (pqRadius pq * t)| ≤
          fixedVal bochBase (((FixedIv.ofInt bochBase 1).add ((zIv.invPos bochBase).divNat 2)).mul bochBase
            (mBoundLit.mul bochBase ((zIv.sqrtNonneg bochBase).invPos bochBase))).hi := by
        have h2 := le_trans h1 hmono
        have h2' : (1 + 1 / (2 * (pqRadius pq * fixedVal bochBase aInt))) *
            (((7980 : ℝ) / 10000) / Real.sqrt (pqRadius pq * fixedVal bochBase aInt)) =
            (1 + 1 / (2 * (pqRadius pq * fixedVal bochBase aInt))) *
            (((7980 : ℝ) / 10000) * (Real.sqrt (pqRadius pq * fixedVal bochBase aInt))⁻¹) := by
          ring
        exact le_trans (h2.trans_eq h2') hj1b_iv.2
      have hle_one : |besselJ0Deriv (pqRadius pq * t)| ≤ fixedVal bochBase (bochBase : Int) := by
        unfold fixedVal; rw [Int.cast_natCast, div_self hbr.ne']; exact abs_besselJ0Deriv_le_one _
      unfold fixedVal at hle_j1b hle_one ⊢
      rcases le_total (bochBase : Int)
          (((FixedIv.ofInt bochBase 1).add ((zIv.invPos bochBase).divNat 2)).mul bochBase
            (mBoundLit.mul bochBase ((zIv.sqrtNonneg bochBase).invPos bochBase))).hi with hmin | hmin
      · rw [min_eq_left hmin]; exact hle_one
      · rw [min_eq_right hmin]; exact hle_j1b
    · unfold fixedVal; rw [Int.cast_natCast, div_self hbr.ne']; exact abs_besselJ0Deriv_le_one _
  have hmul := mul_le_mul habs_cr hj1_bd (abs_nonneg _) (le_trans (abs_nonneg _) habs_cr)
  have hp := FixedIv.mul_sound bochBase_pos (FixedIv.point_sound bochBase (max (-cri.lo) cri.hi))
    (FixedIv.point_sound bochBase ub)
  rw [abs_mul]
  exact le_trans hmul hp.2

theorem abs_bochnerGDeriv2_le_two_l2Half (t : ℝ) :
    |bochnerGDeriv2 t| ≤ 2 * fixedVal bochBase l2HalfLit.hi := by
  have htab := rad_cIn_cr_sound
  have hbr : (0 : ℝ) < (bochBase : ℝ) := Nat.cast_pos.mpr bochBase_pos
  have hl2_eq : l2HalfLit = (List.zip radIvLits cInIvLits).foldl
      (fun acc p => acc.add (((FixedIv.point (max (-p.2.lo) p.2.hi)).mul bochBase (p.1.sqr bochBase)).divNat 4))
      (FixedIv.ofInt bochBase 0) := by
    decide +kernel
  have hfold_hi : ∀ (L : List (FixedIv × FixedIv)) (f : FixedIv × FixedIv → FixedIv) (acc : FixedIv),
      (L.foldl (fun a p => a.add (f p)) acc).hi = acc.hi + (L.map (fun p => (f p).hi)).sum := by
    intro L f; induction L with
    | nil => intro acc; simp
    | cons x r ih => intro acc; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; simp [FixedIv.add]; omega
  rw [hl2_eq, hfold_hi]
  have h0hi : (FixedIv.ofInt bochBase 0).hi = 0 := by decide
  rw [h0hi, zero_add]
  have hlp : pairClassesPQ.length = 108 := by decide
  have hlc : cInInt.length = 108 := by decide
  have hlr : radIvLits.length = 108 := by decide
  have hlci : cInIvLits.length = 108 := by decide
  have habs_sum : ∀ (xs : List ℝ) (ys : List Int), xs.length = ys.length →
      (∀ i < xs.length, |xs.getD i 0| ≤ 2 * fixedVal bochBase (ys.getD i 0)) →
      |xs.sum| ≤ 2 * fixedVal bochBase ys.sum := by
    intro xs; induction xs with
    | nil => intro ys hl _; cases ys with | nil => simp [fixedVal] | cons _ _ => simp at hl
    | cons x xr ih =>
        intro ys hl hpt
        cases ys with
        | nil => simp at hl
        | cons y yr =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
            have h0 : |x| ≤ 2 * fixedVal bochBase y := by simpa using hpt 0 (by simp)
            have hr := ih yr hl (fun i hi => by simpa using hpt (i + 1) (by simp; omega))
            simp only [List.sum_cons]
            have htri := abs_add_le x xr.sum
            unfold fixedVal at h0 hr ⊢; rw [Int.cast_add, add_div]; linarith
  unfold bochnerGDeriv2
  refine habs_sum _ _ (by simp [hlp, hlc, hlr, hlci]) fun i hi => ?_
  have hiN : i < 108 := by simp [hlp, hlc] at hi; exact hi
  set pq := pairClassesPQ.getD i (0, 0)
  set c := cInInt.getD i 0
  set ri := radIvLits.getD i ⟨0, 0⟩
  set ci := cInIvLits.getD i ⟨0, 0⟩
  have hget1 : (List.zipWith (fun pq (c : Int) => ((c : ℝ) / (dRat : ℝ)) * (pqRadius pq) ^ 2 * besselJ0Deriv2 (pqRadius pq * t))
      pairClassesPQ cInInt).getD i 0 =
      ((c : ℝ) / (dRat : ℝ)) * (pqRadius pq) ^ 2 * besselJ0Deriv2 (pqRadius pq * t) :=
    getD_zipWith _ 0 (0, 0) 0 pairClassesPQ cInInt i (by omega) (by omega)
  have hget2 : ((List.zip radIvLits cInIvLits).map (fun p =>
      (((FixedIv.point (max (-p.2.lo) p.2.hi)).mul bochBase (p.1.sqr bochBase)).divNat 4).hi)).getD i 0 =
      (((FixedIv.point (max (-ci.lo) ci.hi)).mul bochBase (ri.sqr bochBase)).divNat 4).hi := by
    rw [getD_map _ ((⟨0, 0⟩ : FixedIv), (⟨0, 0⟩ : FixedIv)) 0 _ i (by simp [hlr, hlci]; omega),
      getD_zip (⟨0, 0⟩ : FixedIv) (⟨0, 0⟩ : FixedIv) radIvLits cInIvLits i (by omega) (by omega)]
  rw [hget1, hget2]
  have hci := htab.2.1 i hiN
  have habs_c : |(c : ℝ) / (dRat : ℝ)| ≤ fixedVal bochBase (max (-ci.lo) ci.hi) := by
    rw [abs_le]; unfold fixedVal
    have h1 : -((max (-ci.lo) ci.hi : Int) : ℝ) ≤ (ci.lo : ℝ) := by
      have : ((-ci.lo : Int) : ℝ) ≤ (max (-ci.lo) ci.hi : Int) := by exact_mod_cast le_max_left (-ci.lo) ci.hi
      rw [Int.cast_neg] at this; linarith
    have h2 : (ci.hi : ℝ) ≤ (max (-ci.lo) ci.hi : Int) := by exact_mod_cast le_max_right (-ci.lo) ci.hi
    constructor
    · have := div_le_div_of_nonneg_right h1 hbr.le; rw [neg_div] at this; exact le_trans this hci.1
    · exact le_trans hci.2 (div_le_div_of_nonneg_right h2 hbr.le)
  have hsq : (ri.sqr bochBase).contains bochBase ((pqRadius pq) ^ 2) := by
    simpa only [sq] using FixedIv.sqr_sound bochBase_pos (htab.1 i hiN)
  have hdiv := FixedIv.divNat_sound bochBase_pos (by decide : 0 < 4)
    (FixedIv.mul_sound bochBase_pos (FixedIv.point_sound bochBase (max (-ci.lo) ci.hi)) hsq)
  have hbd2 := abs_besselJ0Deriv2_le_half (pqRadius pq * t)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (pqRadius pq))]
  have h1 : |(c : ℝ) / (dRat : ℝ)| * (pqRadius pq) ^ 2 * |besselJ0Deriv2 (pqRadius pq * t)| ≤
      fixedVal bochBase (max (-ci.lo) ci.hi) * (pqRadius pq) ^ 2 * ((1 : ℝ) / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right habs_c (sq_nonneg _)) hbd2 (abs_nonneg _)
      (mul_nonneg (le_trans (abs_nonneg _) habs_c) (sq_nonneg _))
  have h2 := hdiv.2
  push_cast at h2
  linarith


end C100a
