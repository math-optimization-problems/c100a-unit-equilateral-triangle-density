module

public import C100a.CombGeomSound
import Mathlib.Tactic

/-!
# Soundness of `pairsAndHmOk`, Hypermetric Inequalities, & Transfer Cancellation (`C_100a v2.1`)
-/

@[expose] public section

namespace C100a

open MeasureTheory Real Set Finset
open scoped Classical

/-! ## 1. `pairsAndHmOk` & Hypermetric Averages -/

private lemma pqRadius_sq {pq : Int × Int} (hpq : pq ∈ pairClassesPQ) :
    0 < pqRadius pq ∧ (pqRadius pq) ^ 2 = ((pq.1 : ℝ) + (pq.2 : ℝ) * Real.sqrt 33) / (radDen : ℝ) := by
  have hpos := pqVal_pos hpq
  have hrd : (0 : ℝ) < (radDen : ℝ) := by unfold radDen; norm_num
  have hdiv : 0 < ((pq.1 : ℝ) + (pq.2 : ℝ) * Real.sqrt 33) / (radDen : ℝ) := div_pos hpos hrd
  exact ⟨Real.sqrt_pos.mpr hdiv, Real.sq_sqrt hdiv.le⟩

private lemma pair_e2Avg_of_pq {S' : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {idx : Nat}
    (hidx : idx < pairClassesPQ.length)
    (hsq : sqDist2 p q = (((pairClassesPQ.getD idx (0, 0)).1 : ℝ) + ((pairClassesPQ.getD idx (0, 0)).2 : ℝ) * Real.sqrt 33) / (radDen : ℝ)) :
    e2Avg (patInd S' [p, q]) = radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD idx (0, 0))) := by
  have hmem : pairClassesPQ.getD idx (0, 0) ∈ pairClassesPQ := by rw [list_getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
  obtain ⟨hrp, hrsq⟩ := pqRadius_sq hmem
  exact e2Avg_patInd_pair hrp (hsq.trans hrsq.symm)

private def pnDot (pn : Nat × Nat) (g : Nat → ℝ) : ℝ :=
  ∑ i ∈ Finset.range 108, (((laneGet pn.1 i : Int) - (laneGet pn.2 i : Int) : ℝ)) * g i

private lemma pnDot_addLane {B D : Nat} {pn : Nat × Nat} {idx : Nat} {dv : Int} (g : Nat → ℝ)
    (hpn : pnBounded B pn) (hidx : idx < 108) (hdv : dv.natAbs < D) (hsum : B + D ≤ 2 ^ 64) :
    pnDot (addLanePN pn idx dv) g = pnDot pn g + (dv : ℝ) * g idx := by
  obtain ⟨_, hd⟩ := addLanePN_spec hpn (by omega : idx < 2 ^ 12) hdv hsum
  unfold pnDot
  have hrew : ∀ i ∈ Finset.range 108,
      (((laneGet (addLanePN pn idx dv).1 i : Int) - (laneGet (addLanePN pn idx dv).2 i : Int) : ℝ)) * g i =
      (((laneGet pn.1 i : Int) - (laneGet pn.2 i : Int) : ℝ)) * g i + (if i = idx then (dv : ℝ) * g i else 0) := fun i hi => by
    have h1 := hd i (by have := Finset.mem_range.mp hi; omega)
    have h2 : ((laneGet (addLanePN pn idx dv).1 i : Int) - (laneGet (addLanePN pn idx dv).2 i : Int) : ℝ) =
        (((laneGet pn.1 i : Int) - (laneGet pn.2 i : Int)) : ℝ) + ((if i = idx then dv else 0 : Int) : ℝ) := by exact_mod_cast h1
    rw [h2]; split_ifs <;> simp [add_mul]
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hidx)]

private lemma pnBounded_add {B1 B2 : Nat} {a b : Nat × Nat}
    (ha : pnBounded B1 a) (hb : pnBounded B2 b) (hsum : B1 + B2 ≤ 2 ^ 64) (g : Nat → ℝ) :
    pnBounded (B1 + B2) (a.1 + b.1, a.2 + b.2) ∧ pnDot (a.1 + b.1, a.2 + b.2) g = pnDot a g + pnDot b g := by
  have hp := laneGet_add_no_carry (2 ^ 12) a.1 b.1 ha.1 hb.1 (fun i hi => by have := (ha.2.2 i hi).1; have := (hb.2.2 i hi).1; omega)
  have hn := laneGet_add_no_carry (2 ^ 12) a.2 b.2 ha.2.1 hb.2.1 (fun i hi => by have := (ha.2.2 i hi).2; have := (hb.2.2 i hi).2; omega)
  refine ⟨⟨hp.1, hn.1, fun i hi => ⟨by rw [hp.2 i hi]; have := (ha.2.2 i hi).1; have := (hb.2.2 i hi).1; omega,
    by rw [hn.2 i hi]; have := (ha.2.2 i hi).2; have := (hb.2.2 i hi).2; omega⟩⟩, ?_⟩
  unfold pnDot; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => by
    have hi' : i < 2 ^ 12 := by have := Finset.mem_range.mp hi; omega
    rw [hp.2 i hi', hn.2 i hi']; push_cast; ring

private lemma foldl_add_int : ∀ (xs : List Int) (acc : Int), xs.foldl (· + ·) acc = acc + xs.sum
  | [], _ => by simp
  | x :: r, acc => by rw [List.foldl_cons, List.sum_cons, foldl_add_int r (acc + x)]; omega

private lemma list_sum_range_getD {α : Type} [AddCommMonoid α] (z : α) : ∀ (xs : List α),
    ((List.range xs.length).map fun i => xs.getD i z).sum = xs.sum
  | [] => rfl
  | x :: r => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
          List.getD_cons_zero, List.sum_cons]
      exact congrArg (x + ·) (list_sum_range_getD z r)

private lemma int_cast_list_sum (l : List Int) :
    Int.cast (R := ℝ) l.sum = (l.map Int.cast).sum := by
  induction l with | nil => simp | cons a r ih => simp [ih]

private lemma foldl_false_keep {α : Type} (f : Bool × Nat × Nat → α → Bool × Nat × Nat)
    (hf : ∀ pn x, (f (false, pn) x).1 = false) :
    ∀ (xs : List α) (pn : Nat × Nat), (xs.foldl f (false, pn)).1 = false
  | [], _ => rfl
  | x :: r, pn => by
      rw [List.foldl_cons, show f (false, pn) x = (false, (f (false, pn) x).2) from Prod.ext (hf pn x) rfl]
      exact foldl_false_keep f hf r _

private lemma foldl_nested_false (f : Nat → Bool × Nat × Nat → Nat → Bool × Nat × Nat)
    (hf : ∀ i pn d, (f i (false, pn) d).1 = false) (m : Nat) (pn : Nat × Nat) :
    ((List.range m).foldl (fun stI i => (List.range (m - (i + 1))).foldl (f i) stI) (false, pn)).1 = false :=
  foldl_false_keep _ (fun pn' i => foldl_false_keep (f i) (hf i) _ pn') (List.range m) pn

private lemma sum_map_single_e2Avg {S' : Set (ℝ × ℝ)} (hSm : MeasurableSet S') (w : Nat → ℝ) (q : Nat → ℝ × ℝ) :
    ∀ (l : List Nat), ((l.map fun i => (w i, [q i])).map fun it => it.1 * e2Avg (patInd S' it.2)).sum = (l.map w).sum * (volume S').toReal
  | [] => by simp
  | i :: r => by
      rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul,
          e2Avg_patInd_single hSm (q i), sum_map_single_e2Avg hSm w q r]

private lemma simp_hm_ineq {S' : Set (ℝ × ℝ)} {x : Int} {p : Nat × Nat} {V : ℝ}
    (h : ((x - 0 : Int) : ℝ) * V + (pnDot p (fun m => radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0)))) -
      pnDot (0, 0) (fun m => radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0))))) ≤ 0)
    (hz : pnDot (0, 0) (fun m => radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0)))) = 0) :
    (x : ℝ) * V + (pnDot p (fun m => radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0)))) - 0) ≤ 0 := by
  rwa [sub_zero, hz] at h

private lemma e2Avg_hypermetric_nonneg {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R)
    (pts : List (ℝ × ℝ)) (bv : List Int) (lam : Int)
    (hlam : 0 ≤ lam) (hlen : pts.length = bv.length)
    (hbv : ∀ b ∈ bv, b = -1 ∨ b = 1) (hbd : ∀ q ∈ pts, sqDist2 q (0, 0) ≤ 25) :
    (0 : ℝ) ≤
      ((bv.foldl (fun s b => if b == -1 then s + lam else s) 0 : Int) : ℝ) * (volume S').toReal +
      ∑ i : Fin pts.length, ∑ j ∈ Finset.univ.filter (fun j : Fin pts.length => i < j),
        ((lam * bv.getD i.val 0 * bv.getD j.val 0 : Int) : ℝ) *
          e2Avg (patInd S' [pts.getD i.val (0, 0), pts.getD j.val (0, 0)]) := by
  let m := pts.length
  let sItems : List (ℝ × List (ℝ × ℝ)) := (List.range m).map fun i =>
    ((if bv.getD i 0 == -1 then (lam : ℝ) else 0), [pts.getD i (0, 0)])
  let pItems : List (ℝ × List (ℝ × ℝ)) := (List.range m).flatMap fun i =>
    (List.range (m - (i + 1))).map fun d =>
      let j := i + 1 + d
      (((lam * bv.getD i 0 * bv.getD j 0 : Int) : ℝ), [pts.getD i (0, 0), pts.getD j (0, 0)])
  let items := sItems ++ pItems
  have hok : PatItemsOk items := by
    intro it hit; rcases List.mem_append.mp hit with hs | hp
    · rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi; exact ⟨by simp, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; rw [list_getD_eq_getElem _ _ hi]; exact hbd _ (List.getElem_mem hi)⟩
    · rcases List.mem_flatMap.mp hp with ⟨i, hi, hd⟩; rw [List.mem_range] at hi
      rcases List.mem_map.mp hd with ⟨d, hd', rfl⟩; rw [List.mem_range] at hd'
      refine ⟨by simp, fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> (rw [list_getD_eq_getElem _ _ (by omega)]; exact hbd _ (List.getElem_mem _))⟩
  have hp_eq : ∀ (g : Nat → Nat → ℝ),
      ((List.range m).flatMap fun i => (List.range (m - (i + 1))).map fun d => g i (i + 1 + d)).sum =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), g i.val j.val := fun g => by
    have hsf : ∀ (l : List Nat) (f : Nat → List ℝ), (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := fun l f => by
      induction l with | nil => simp | cons a r ih => simp [List.flatMap_cons, List.sum_append, ih]
    rw [hsf, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_nbij (fun d => if h : i.val + 1 + d < m then ⟨i.val + 1 + d, h⟩ else i)
      (fun d hd => by
        have hd' := Finset.mem_range.mp hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [dite_eq_left (by omega)]; exact show i.val < i.val + 1 + d by omega)
      (fun a ha b hb heq => by
        have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
        simp only [show i.val + 1 + a < m by omega, show i.val + 1 + b < m by omega, ↓reduceDIte, Fin.mk.injEq] at heq; omega)
      (fun j hj => ⟨j.val - (i.val + 1), Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; rw [Fin.lt_def] at this; omega),
        by have := (Finset.mem_filter.mp hj).2; rw [Fin.lt_def] at this; simp [show i.val + 1 + (j.val - (i.val + 1)) = j.val by omega, j.isLt]⟩)
      (fun d hd => by have hd' := Finset.mem_range.mp hd; simp [show i.val + 1 + d < m by omega])
  have hneg_ok : PatItemsOk (items.map fun it => (-it.1, it.2)) := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact hok x hx
  have hnn_pt : ∀ t θ refl, 0 ≤ evalPatItems S' items t θ refl := fun t θ refl => by
    have hhm := hypermetric_pm1_nonneg (m := m) (fun i => bv.getD i.val 0)
      (fun i => by rw [list_getD_eq_getElem _ _ (by omega : i.val < bv.length)]; exact hbv _ (List.getElem_mem _))
      (fun i => patInd S' [pts.getD i.val (0, 0)] t θ refl)
      (fun i => by unfold patInd; split_ifs <;> simp)
    have hlamR : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    have hscaled := mul_nonneg hlamR hhm
    have hev : evalPatItems S' items t θ refl = (lam : ℝ) * (∑ i : Fin m, (if bv.getD i.val 0 = -1 then (1 : ℝ) else 0) * patInd S' [pts.getD i.val (0, 0)] t θ refl +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), ((bv.getD i.val 0 * bv.getD j.val 0 : Int) : ℝ) *
          (patInd S' [pts.getD i.val (0, 0)] t θ refl * patInd S' [pts.getD j.val (0, 0)] t θ refl)) := by
      unfold evalPatItems; dsimp only [items, sItems, pItems]
      rw [List.map_append, List.sum_append, mul_add]; congr 1
      · rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply]; by_cases h : bv.getD i.val 0 = -1 <;> simp
      · rw [List.map_flatMap, Finset.mul_sum]
        have hm1 : ((List.range m).flatMap fun i => ((List.range (m - (i + 1))).map fun d =>
            (((lam * bv.getD i 0 * bv.getD (i + 1 + d) 0 : Int) : ℝ), [pts.getD i (0, 0), pts.getD (i + 1 + d) (0, 0)])).map
            fun it => it.1 * patInd S' it.2 t θ refl) =
          (List.range m).flatMap fun i => (List.range (m - (i + 1))).map fun d =>
            ((lam * bv.getD i 0 * bv.getD (i + 1 + d) 0 : Int) : ℝ) * patInd S' [pts.getD i (0, 0), pts.getD (i + 1 + d) (0, 0)] t θ refl := by
          congr 1; funext i; rw [List.map_map]; rfl
        rw [hm1, hp_eq (fun i j => ((lam * bv.getD i 0 * bv.getD j 0 : Int) : ℝ) * patInd S' [pts.getD i (0, 0), pts.getD j (0, 0)] t θ refl)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        have hmul : patInd S' [pts.getD i.val (0, 0), pts.getD j.val (0, 0)] t θ refl =
            patInd S' [pts.getD i.val (0, 0)] t θ refl * patInd S' [pts.getD j.val (0, 0)] t θ refl := by
          unfold patInd; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          by_cases h1 : rigid2 t θ refl (pts.getD i.val (0, 0)) ∈ S' <;> by_cases h2 : rigid2 t θ refl (pts.getD j.val (0, 0)) ∈ S' <;>
            simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
        rw [hmul]; push_cast; ring
    linarith
  have hle0 := e2Avg_evalPatItems_le_const hR hSm hSsub hneg_ok 0 fun t θ refl => by
    have : evalPatItems S' (items.map fun it => (-it.1, it.2)) t θ refl = -evalPatItems S' items t θ refl := by
      unfold evalPatItems; clear hok hneg_ok hnn_pt; induction items with
      | nil => simp
      | cons x r ih => simp only [List.map_cons, List.sum_cons, neg_mul, ih]; ring
    linarith [hnn_pt t θ refl]
  have hnn : 0 ≤ (items.map fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
    have : ((items.map fun it => (-it.1, it.2)).map fun it => it.1 * e2Avg (patInd S' it.2)).sum =
        -(items.map fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
      clear hok hneg_ok hnn_pt hle0; induction items with
      | nil => simp
      | cons x r ih => simp only [List.map_cons, List.sum_cons, neg_mul, ih]; ring
    linarith
  have hfold_s : ∀ (bs : List Int) (acc : Int), bs.foldl (fun s b => if b == -1 then s + lam else s) acc =
      acc + (bs.map fun b => if b == -1 then lam else 0).sum := by
    intro bs; induction bs with | nil => intro _; simp | cons b r ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
  dsimp only [items, sItems, pItems] at hnn
  rw [List.map_append, List.sum_append] at hnn
  have hs_eq : (((List.range m).map fun i => ((if bv.getD i 0 == -1 then (lam : ℝ) else 0), [pts.getD i (0, 0)])).map fun it => it.1 * e2Avg (patInd S' it.2)).sum =
      ((bv.foldl (fun s b => if b == -1 then s + lam else s) 0 : Int) : ℝ) * (volume S').toReal := by
    dsimp only [m]; rw [sum_map_single_e2Avg hSm, hfold_s, zero_add, int_cast_list_sum, List.map_map, hlen]
    apply congrArg (· * (volume S').toReal)
    clear * -
    induction bv with
    | nil => simp
    | cons b r ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
            List.getD_cons_zero, List.map_cons, List.sum_cons]
        exact congrArg₂ (· + ·) (by dsimp only [Function.comp_apply]; split_ifs <;> simp) ih
  have hp_eq2 : ((((List.range m).flatMap fun i => (List.range (m - (i + 1))).map fun d =>
      (((lam * bv.getD i 0 * bv.getD (i + 1 + d) 0 : Int) : ℝ), [pts.getD i (0, 0), pts.getD (i + 1 + d) (0, 0)])).map
      fun it => it.1 * e2Avg (patInd S' it.2)).sum) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((lam * bv.getD i.val 0 * bv.getD j.val 0 : Int) : ℝ) * e2Avg (patInd S' [pts.getD i.val (0, 0), pts.getD j.val (0, 0)]) := by
    rw [List.map_flatMap]
    have hm1 : ((List.range m).flatMap fun i => ((List.range (m - (i + 1))).map fun d =>
        (((lam * bv.getD i 0 * bv.getD (i + 1 + d) 0 : Int) : ℝ), [pts.getD i (0, 0), pts.getD (i + 1 + d) (0, 0)])).map
        fun it => it.1 * e2Avg (patInd S' it.2)) =
      (List.range m).flatMap fun i => (List.range (m - (i + 1))).map fun d =>
        ((lam * bv.getD i 0 * bv.getD (i + 1 + d) 0 : Int) : ℝ) * e2Avg (patInd S' [pts.getD i (0, 0), pts.getD (i + 1 + d) (0, 0)]) := by
      congr 1; funext i; rw [List.map_map]; rfl
    rw [hm1, hp_eq (fun i j => ((lam * bv.getD i 0 * bv.getD j 0 : Int) : ℝ) * e2Avg (patInd S' [pts.getD i (0, 0), pts.getD j (0, 0)]))]
  linarith

private lemma foldl_neg_int : ∀ (bs : List Int) (lam acc : Int),
    bs.foldl (fun s b => if b == -1 then s - lam else s) acc =
    acc - bs.foldl (fun s b => if b == -1 then s + lam else s) 0 := by
  intro bs lam; induction bs with
  | nil => intro acc; simp
  | cons b r ih =>
      intro acc; simp only [List.foldl_cons, ih]
      have hshift : ∀ (xs : List Int) (a : Int), xs.foldl (fun s x => if x == -1 then s + lam else s) a =
          a + xs.foldl (fun s x => if x == -1 then s + lam else s) 0 := by
        intro xs; induction xs with | nil => intro _; simp | cons x t iht => intro a; rw [List.foldl_cons, List.foldl_cons, iht (if x == -1 then a + lam else a), iht (if x == -1 then 0 + lam else 0)]; split_ifs <;> omega
      rw [hshift r (if b == -1 then 0 + lam else 0)]; split_ifs <;> omega

private noncomputable def pairG (S' : Set (ℝ × ℝ)) (m : Nat) : ℝ :=
  radAutocorr2 (ind2 S') (pqRadius (pairClassesPQ.getD m (0, 0)))

private lemma pairClassesPQ_len_eq : pairClassesPQ.length = 108 := by decide

private lemma radDen_pos_real : (0 : ℝ) < (radDen : ℝ) := by unfold radDen; norm_num

private lemma foldProbePN_sound (S' : Set (ℝ × ℝ)) (cs : List (Int × Int × Int × Int)) (ps : List (Nat × Nat × Int))
    (hp_ok : (foldProbePN cs ps).1 = true) (hp_len : ps.length < 4096) :
    pnBounded (1 + ps.length * 2 ^ 44) (foldProbePN cs ps).2 ∧
    pnDot (foldProbePN cs ps).2 (pairG S') =
      ((ps.filterMap fun (i, j, w) => if w == 0 then none else some ((w : ℝ), [ptV2 (cs.getD i (0,0,0,0)), ptV2 (cs.getD j (0,0,0,0))])).map
        fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
  let g := pairG S'
  have hpqL := pairClassesPQ_len_eq
  have hrd_ne : (radDen : ℝ) ≠ 0 := radDen_pos_real.ne'
  let step : Bool × Nat × Nat → Nat × Nat × Int → Bool × Nat × Nat := fun st e =>
    if !st.1 then st else
      let pq := dist2V2Pure (cs.getD e.1 (0,0,0,0)) (cs.getD e.2.1 (0,0,0,0))
      let ex := (pq.1 * (radDen : Int)) % 1296 == 0 && (pq.2 * (radDen : Int)) % 1296 == 0
      let idx := pqIdx (pq.1 * (radDen : Int) / 1296) (pq.2 * (radDen : Int) / 1296)
      let ok := decide (e.1 < cs.length ∧ e.2.1 < cs.length ∧ e.2.2.natAbs < 1 <<< 44) && ex && decide (0 ≤ idx)
      (ok, if 0 ≤ idx then addLanePN st.2 idx.toNat e.2.2 else st.2)
  have hkf := foldl_false_keep step (fun _ _ => rfl)
  have haux : ∀ (qs : List (Nat × Nat × Int)) (st : Bool × Nat × Nat) (B : Nat),
      pnBounded B st.2 → B + qs.length * 2 ^ 44 ≤ 2 ^ 64 →
      (qs.foldl step st).1 = true → st.1 = true ∧ pnBounded (B + qs.length * 2 ^ 44) (qs.foldl step st).2 ∧
        pnDot (qs.foldl step st).2 g = pnDot st.2 g + ((qs.filterMap fun (i, j, w) => if w == 0 then none else some ((w : ℝ), [ptV2 (cs.getD i (0,0,0,0)), ptV2 (cs.getD j (0,0,0,0))])).map
          fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
    intro qs; induction qs with
    | nil => intro st B hb _ hr; exact ⟨hr, by simpa using hb, by simp⟩
    | cons e rest ih =>
        intro st B hb hsum hr; rw [List.foldl_cons] at hr ⊢; simp only [List.length_cons, Nat.succ_mul] at hsum ⊢
        have hst1 : st.1 = true := by
          cases hs : st.1
          · rw [show step st e = (false, st.2) by dsimp only [step]; rw [hs]; exact Prod.ext hs rfl, hkf] at hr
            exact absurd hr Bool.false_ne_true
          · rfl
        set pq := dist2V2Pure (cs.getD e.1 (0,0,0,0)) (cs.getD e.2.1 (0,0,0,0))
        set idx := pqIdx (pq.1 * (radDen : Int) / 1296) (pq.2 * (radDen : Int) / 1296) with hidx_def
        set okE := decide (e.1 < cs.length ∧ e.2.1 < cs.length ∧ e.2.2.natAbs < 1 <<< 44) &&
            ((pq.1 * (radDen : Int)) % 1296 == 0 && (pq.2 * (radDen : Int)) % 1296 == 0) && decide (0 ≤ idx)
        have hstep_eq : step st e = (okE, if 0 ≤ idx then addLanePN st.2 idx.toNat e.2.2 else st.2) := by
          dsimp only [step, okE, idx, pq]; rw [hst1]; rfl
        rw [hstep_eq] at hr ⊢
        by_cases hok1 : okE = true
        · have hok1' := hok1; dsimp only [okE] at hok1'
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok1'
          obtain ⟨⟨⟨_, _, hwb⟩, ⟨hm1, hm2⟩⟩, hnn⟩ := hok1'
          have hnn' : 0 ≤ pqIdx (pq.1 * (radDen : Int) / 1296) (pq.2 * (radDen : Int) / 1296) := hidx_def ▸ hnn
          obtain ⟨_, hlt, hget⟩ := pqIdxAux_eq pairClassesPQ 0 _ _ idx.toNat
            (by rw [show idx = pqIdx _ _ from hidx_def]; exact (Int.toNat_of_nonneg hnn').symm)
          rw [Nat.zero_add, hpqL] at hlt; rw [Nat.sub_zero] at hget
          have hB1 : B + 2 ^ 44 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) B) hsum
          have hb1 := (addLanePN_spec (idx := idx.toNat) (dv := e.2.2) (D := 2 ^ 44) hb (by omega) hwb hB1).1
          have hdot1 := pnDot_addLane (idx := idx.toNat) (dv := e.2.2) (D := 2 ^ 44) g hb hlt hwb hB1
          rw [ite_eq_left hnn] at hr ⊢
          have hre : B + 2 ^ 44 + rest.length * 2 ^ 44 = B + (rest.length * 2 ^ 44 + 2 ^ 44) := by omega
          obtain ⟨_, hb2, hdot2⟩ := ih (okE, addLanePN st.2 idx.toNat e.2.2) (B + 2 ^ 44) hb1 (hre.symm ▸ hsum) hr
          refine ⟨hst1, hre ▸ hb2, ?_⟩
          rw [hdot2]; dsimp only; rw [hdot1, List.filterMap_cons]
          by_cases hw : e.2.2 = 0
          · simp [hw]
          · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
            have hsq : sqDist2 (ptV2 (cs.getD e.1 (0,0,0,0))) (ptV2 (cs.getD e.2.1 (0,0,0,0))) =
                (((pairClassesPQ.getD idx.toNat (0, 0)).1 : ℝ) + ((pairClassesPQ.getD idx.toNat (0, 0)).2 : ℝ) * Real.sqrt 33) / (radDen : ℝ) := by
              rw [hget]; have hpt := ptV2_sqDist (cs.getD e.1 (0,0,0,0)) (cs.getD e.2.1 (0,0,0,0))
              have hq1 : pq.1 * (radDen : Int) = 1296 * (pq.1 * (radDen : Int) / 1296) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hm1)).symm
              have hq2 : pq.2 * (radDen : Int) = 1296 * (pq.2 * (radDen : Int) / 1296) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hm2)).symm
              have hq1R : (pq.1 : ℝ) * (radDen : ℝ) = 1296 * ((pq.1 * (radDen : Int) / 1296 : Int) : ℝ) := by exact_mod_cast hq1
              have hq2R : (pq.2 : ℝ) * (radDen : ℝ) = 1296 * ((pq.2 * (radDen : Int) / 1296 : Int) : ℝ) := by exact_mod_cast hq2
              rw [show dist2V2 _ _ = pq from rfl] at hpt
              clear * - hpt hq1R hq2R hrd_ne
              field_simp [hrd_ne]
              have hlin : 1296 * (sqDist2 (ptV2 (cs.getD e.1 (0,0,0,0))) (ptV2 (cs.getD e.2.1 (0,0,0,0))) * (radDen : ℝ)) =
                  1296 * (((pq.1 * (radDen : Int) / 1296 : Int) : ℝ) + ((pq.2 * (radDen : Int) / 1296 : Int) : ℝ) * Real.sqrt 33) := by
                linear_combination (radDen : ℝ) * hpt + hq1R + Real.sqrt 33 * hq2R
              linarith
            rw [pair_e2Avg_of_pq (by omega) hsq]; dsimp only [g, pairG]; ring
        · have hf : okE = false := Bool.eq_false_iff.mpr hok1
          rw [hf, hkf] at hr; exact absurd hr Bool.false_ne_true
  unfold foldProbePN at hp_ok ⊢
  have hc : 1 + 4096 * 2 ^ 44 ≤ 2 ^ 64 := by decide
  obtain ⟨_, hb, hd⟩ := haux ps (true, 0, 0) 1 (pnBounded_zero 1 (by decide))
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ 44) hp_len.le) 1) hc) hp_ok
  have hz : pnDot (0, 0) g = 0 := by simp [pnDot, laneGet]
  exact ⟨hb, by dsimp only [g] at hd hz; linarith⟩

private lemma listToPN_sound (S' : Set (ℝ × ℝ))
    (hcL : cInInt.length = 108) (hcin_wb : ∀ v ∈ cInInt, v.natAbs < 2 ^ 44) :
    pnBounded (1 + 108 * 2 ^ 44) (listToPN cInInt 0 (0, 0)) ∧
    pnDot (listToPN cInInt 0 (0, 0)) (pairG S') =
      (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 (ind2 S') (pqRadius pq)) pairClassesPQ cInInt).sum := by
  let g := pairG S'
  have hpqL := pairClassesPQ_len_eq
  have haux : ∀ (vs : List Int) (off : Nat) (pn : Nat × Nat) (B : Nat),
      pnBounded B pn → off + vs.length = 108 → (∀ v ∈ vs, v.natAbs < 2 ^ 44) → B + vs.length * 2 ^ 44 ≤ 2 ^ 64 →
      pnBounded (B + vs.length * 2 ^ 44) (listToPN vs off pn) ∧
      pnDot (listToPN vs off pn) g = pnDot pn g + ((List.range vs.length).map fun k => (vs.getD k 0 : ℝ) * g (off + k)).sum := by
    intro vs; induction vs with
    | nil => intro _ _ B hb _ _ _; exact ⟨by simpa [listToPN] using hb, by simp [listToPN]⟩
    | cons v r ih =>
        intro off pn B hb ho hv hsum
        rw [listToPN]
        rw [List.length_cons] at ho hsum ⊢
        rw [Nat.succ_mul] at hsum ⊢
        have hv0 := hv v (List.mem_cons_self ..)
        have hB1 : B + 2 ^ 44 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) B) hsum
        have hre : B + 2 ^ 44 + r.length * 2 ^ 44 = B + (r.length * 2 ^ 44 + 2 ^ 44) := by omega
        have hb1 := (addLanePN_spec (idx := off) (dv := v) (D := 2 ^ 44) hb (by omega) hv0 hB1).1
        have hd1 := pnDot_addLane (idx := off) (dv := v) (D := 2 ^ 44) g hb (by omega) hv0 hB1
        obtain ⟨hb2, hd2⟩ := ih (off + 1) (addLanePN pn off v) (B + 2 ^ 44) hb1 (by omega) (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (hre.symm ▸ hsum)
        refine ⟨hre ▸ hb2, ?_⟩
        rw [hd2, hd1, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, List.getD_cons_zero, Nat.add_zero]
        have htail : (List.map ((fun k => ((v :: r).getD k 0 : ℝ) * g (off + k)) ∘ Nat.succ) (List.range r.length)) =
            (List.map (fun k => (r.getD k 0 : ℝ) * g (off + 1 + k)) (List.range r.length)) :=
          List.map_congr_left fun k _ => by simp only [Function.comp_apply, List.getD_cons_succ, Nat.succ_eq_add_one, show off + (k + 1) = off + 1 + k by omega]
        rw [htail]; ring
  obtain ⟨hb, hd⟩ := haux cInInt 0 (0, 0) 1 (pnBounded_zero 1 (by decide)) (by omega) hcin_wb (by rw [hcL]; decide)
  have hz : pnDot (0, 0) g = 0 := by simp [pnDot, laneGet]
  have hzip : ∀ (n : Nat) (pqs : List (Int × Int)) (cs : List Int), pqs.length = n → cs.length = n →
      ((List.range n).map fun k => (cs.getD k 0 : ℝ) * radAutocorr2 (ind2 S') (pqRadius (pqs.getD k (0, 0)))).sum =
      (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 (ind2 S') (pqRadius pq)) pqs cs).sum := by
    intro n; induction n with
    | zero => intro pqs cs hp hc; cases pqs <;> cases cs <;> simp at hp hc ⊢
    | succ n ihn => intro pqs cs hp hc; cases pqs with | nil => simp at hp | cons pq pr => cases cs with | nil => simp at hc | cons c cr =>
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, List.zipWith_cons_cons, List.sum_cons,
            List.getD_cons_zero, List.getD_cons_zero]
        exact congrArg (_ + ·) (ihn pr cr (by simpa using hp) (by simpa using hc))
  rw [hcL] at hb; rw [hz, zero_add] at hd
  exact ⟨hb, by rw [hd]; simpa [g, pairG] using hzip cInInt.length pairClassesPQ cInInt (by omega) rfl⟩

private lemma hm_pair_fold_sound {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R)
    (m : Nat) (lam : Int) (pts : List (ℝ × ℝ)) (bv : List Int)
    (idxFn : Nat → Nat → Int) (okFn : Nat → Nat → Bool) (st0 : Bool × Nat × Nat) (B : Nat)
    (hm64 : m < 64) (hlam : 0 ≤ lam) (hlam_bd : lam < 2 ^ 44) (hpl : pts.length = m) (hbl : bv.length = m)
    (hbv : ∀ b ∈ bv, b = -1 ∨ b = 1) (hbd : ∀ q ∈ pts, sqDist2 q (0, 0) ≤ 25)
    (hidx_ok : ∀ i < m, ∀ j < m, i < j → okFn i j = true →
      0 ≤ idxFn i j ∧ (idxFn i j).toNat < 108 ∧
      e2Avg (patInd S' [pts.getD i (0, 0), pts.getD j (0, 0)]) = pairG S' (idxFn i j).toNat)
    (hpnB : pnBounded B st0.2) (hsum : B + 4096 * 2 ^ 44 ≤ 2 ^ 64)
    (hres : ((List.range m).foldl (fun stI i =>
      (List.range (m - (i + 1))).foldl (fun stJ d =>
        let j := i + 1 + d
        (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2)) stI) st0).1 = true) :
    let res := (List.range m).foldl (fun stI i =>
      (List.range (m - (i + 1))).foldl (fun stJ d =>
        let j := i + 1 + d
        (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2)) stI) st0
    st0.1 = true ∧ pnBounded (B + 4096 * 2 ^ 44) res.2 ∧
      (((bv.foldl (fun s b => if b == -1 then s - lam else s) 0 : Int) : ℝ) * (volume S').toReal + (pnDot res.2 (pairG S') - pnDot st0.2 (pairG S'))) ≤ 0 := by
  let g := pairG S'
  dsimp only
  let stepJ : Nat → Bool × Nat × Nat → Nat → Bool × Nat × Nat := fun i stJ d =>
    let j := i + 1 + d
    (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2)
  let stepI : Bool × Nat × Nat → Nat → Bool × Nat × Nat := fun stI i =>
    (List.range (m - (i + 1))).foldl (stepJ i) stI
  have hkfJ := fun i => foldl_false_keep (stepJ i) (fun _ _ => by simp [stepJ])
  have hkfI := foldl_false_keep stepI (fun pn i => hkfJ i _ pn)
  have hinner : ∀ (i : Nat) (ds : List Nat) (st : Bool × Nat × Nat) (B0 : Nat),
      i < m → (∀ d ∈ ds, i + 1 + d < m) → pnBounded B0 st.2 → B0 + ds.length * 2 ^ 44 ≤ 2 ^ 64 →
      (ds.foldl (stepJ i) st).1 = true → st.1 = true ∧ pnBounded (B0 + ds.length * 2 ^ 44) (ds.foldl (stepJ i) st).2 ∧
        pnDot (ds.foldl (stepJ i) st).2 g = pnDot st.2 g + (ds.map fun d => let j := i + 1 + d
          (-((lam * bv.getD i 0 * bv.getD j 0 : Int) : ℝ)) * e2Avg (patInd S' [pts.getD i (0, 0), pts.getD j (0, 0)])).sum := by
    intro i ds; induction ds with
    | nil => intro st B0 _ _ hb _ hr; exact ⟨hr, by simpa using hb, by simp⟩
    | cons d dr ih =>
        intro st B0 hi hds hb hs hr
        have hd_lt := hds d (List.mem_cons_self ..)
        rw [List.foldl_cons] at hr ⊢; simp only [List.length_cons, Nat.succ_mul] at hs ⊢
        have hst1 : st.1 = true := by
          cases h : st.1
          · rw [show stepJ i st d = (false, (stepJ i st d).2) by dsimp only [stepJ]; rw [h]; rfl, hkfJ] at hr
            exact absurd hr Bool.false_ne_true
          · rfl
        have hokd : okFn i (i + 1 + d) = true := by
          cases h : okFn i (i + 1 + d)
          · rw [show stepJ i st d = (false, (stepJ i st d).2) by dsimp only [stepJ]; rw [hst1, h]; rfl, hkfJ] at hr
            exact absurd hr Bool.false_ne_true
          · rfl
        obtain ⟨hnn, hlt, hge⟩ := hidx_ok i hi (i + 1 + d) hd_lt (by omega) hokd
        have hbi : bv.getD i 0 = -1 ∨ bv.getD i 0 = 1 := by rw [list_getD_eq_getElem _ _ (by omega)]; exact hbv _ (List.getElem_mem _)
        have hbj : bv.getD (i + 1 + d) 0 = -1 ∨ bv.getD (i + 1 + d) 0 = 1 := by rw [list_getD_eq_getElem _ _ (by omega)]; exact hbv _ (List.getElem_mem _)
        have hna : (-(lam * bv.getD i 0 * bv.getD (i + 1 + d) 0)).natAbs < 2 ^ 44 := by
          rcases hbi with a | a <;> rcases hbj with b | b <;> simp only [a, b, mul_neg, mul_one, neg_neg] <;> omega
        have hB1 : B0 + 2 ^ 44 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) B0) hs
        have hre : B0 + 2 ^ 44 + dr.length * 2 ^ 44 = B0 + (dr.length * 2 ^ 44 + 2 ^ 44) := by omega
        have hb1 := (addLanePN_spec (idx := (idxFn i (i + 1 + d)).toNat) (dv := -(lam * bv.getD i 0 * bv.getD (i + 1 + d) 0)) (D := 2 ^ 44) hb (by omega) hna hB1).1
        have hd1 := pnDot_addLane (idx := (idxFn i (i + 1 + d)).toNat) (dv := -(lam * bv.getD i 0 * bv.getD (i + 1 + d) 0)) (D := 2 ^ 44) g hb hlt hna hB1
        have hsj : stepJ i st d = (true, addLanePN st.2 (idxFn i (i + 1 + d)).toNat (-(lam * bv.getD i 0 * bv.getD (i + 1 + d) 0))) := by
          dsimp only [stepJ]; rw [hst1, hokd, ite_eq_left hnn]; rfl
        rw [hsj] at hr ⊢
        obtain ⟨_, hb2, hd2⟩ := ih _ (B0 + 2 ^ 44) hi (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hb1 (hre.symm ▸ hs) hr
        refine ⟨hst1, hre ▸ hb2, ?_⟩
        rw [hd2]; dsimp only; rw [List.map_cons, List.sum_cons, hd1, Int.cast_neg]
        rw [hge]; dsimp only [g]; ring
  have houter : ∀ (is : List Nat) (st : Bool × Nat × Nat) (B0 : Nat),
      (∀ i ∈ is, i < m) → pnBounded B0 st.2 → B0 + (is.length * m) * 2 ^ 44 ≤ 2 ^ 64 →
      (is.foldl stepI st).1 = true → st.1 = true ∧ pnBounded (B0 + (is.length * m) * 2 ^ 44) (is.foldl stepI st).2 ∧
        pnDot (is.foldl stepI st).2 g = pnDot st.2 g + (is.map fun i => ((List.range (m - (i + 1))).map fun d => let j := i + 1 + d
          (-((lam * bv.getD i 0 * bv.getD j 0 : Int) : ℝ)) * e2Avg (patInd S' [pts.getD i (0, 0), pts.getD j (0, 0)])).sum).sum := by
    intro is; induction is with
    | nil => intro st B0 _ hb _ hr; exact ⟨hr, by simpa using hb, by simp⟩
    | cons i ir ih =>
        intro st B0 his hb hs hr
        have hi := his i (List.mem_cons_self ..)
        rw [List.foldl_cons] at hr ⊢; simp only [List.length_cons, Nat.succ_mul] at hs ⊢
        have hsub_ok : (stepI st i).1 = true := by
          cases h : (stepI st i).1
          · rw [show stepI st i = (false, (stepI st i).2) from Prod.ext h rfl, hkfI] at hr
            exact absurd hr Bool.false_ne_true
          · rfl
        have hml : (m - (i + 1)) * 2 ^ 44 ≤ m * 2 ^ 44 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at hs
        have hre : B0 + m * 2 ^ 44 + ir.length * m * 2 ^ 44 = B0 + (ir.length * m * 2 ^ 44 + m * 2 ^ 44) := by omega
        have hB1 : B0 + (m - (i + 1)) * 2 ^ 44 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hml (Nat.le_add_left _ _)) B0) hs
        obtain ⟨hst1, hb1, hd1⟩ := hinner i (List.range (m - (i + 1))) st B0 hi
          (fun d hd => by rw [List.mem_range] at hd; omega) hb (by rw [List.length_range]; exact hB1) hsub_ok
        have hb1' : pnBounded (B0 + m * 2 ^ 44) (stepI st i).2 :=
          ⟨hb1.1, hb1.2.1, fun k hk => ⟨Nat.lt_of_lt_of_le (by simpa [List.length_range] using (hb1.2.2 k hk).1) (Nat.add_le_add_left hml B0),
            Nat.lt_of_lt_of_le (by simpa [List.length_range] using (hb1.2.2 k hk).2) (Nat.add_le_add_left hml B0)⟩⟩
        obtain ⟨_, hb2, hd2⟩ := ih (stepI st i) (B0 + m * 2 ^ 44) (fun x hx => his x (List.mem_cons_of_mem _ hx)) hb1' (hre.symm ▸ hs) hr
        refine ⟨hst1, ?_, ?_⟩
        · rw [Nat.add_mul]; exact hre ▸ hb2
        · rw [hd2, hd1, List.map_cons, List.sum_cons]; ring
  have hmm : m * m ≤ 4096 := Nat.mul_le_mul hm64.le hm64.le
  have hmm2 := Nat.mul_le_mul_right (2 ^ 44) hmm
  obtain ⟨hst1, hb, hd⟩ := houter (List.range m) st0 B (fun i hi => List.mem_range.mp hi) hpnB
    (by rw [List.length_range]; exact Nat.le_trans (Nat.add_le_add_left hmm2 B) hsum) hres
  have hb' : pnBounded (B + 4096 * 2 ^ 44) ((List.range m).foldl stepI st0).2 :=
    ⟨hb.1, hb.2.1, fun k hk => ⟨Nat.lt_of_lt_of_le (by simpa [List.length_range] using (hb.2.2 k hk).1) (Nat.add_le_add_left hmm2 B),
      Nat.lt_of_lt_of_le (by simpa [List.length_range] using (hb.2.2 k hk).2) (Nat.add_le_add_left hmm2 B)⟩⟩
  have hnn := e2Avg_hypermetric_nonneg hR hSm hSsub pts bv lam hlam (by omega) hbv hbd
  rw [foldl_neg_int, zero_sub, Int.cast_neg]
  have hsum_neg : ((List.range m).map fun i => ((List.range (m - (i + 1))).map fun d =>
      (-((lam * bv.getD i 0 * bv.getD (i + 1 + d) 0 : Int) : ℝ)) * e2Avg (patInd S' [pts.getD i (0, 0), pts.getD (i + 1 + d) (0, 0)])).sum).sum =
    -(∑ i : Fin pts.length, ∑ j ∈ Finset.univ.filter (fun j : Fin pts.length => i < j),
      ((lam * bv.getD i.val 0 * bv.getD j.val 0 : Int) : ℝ) * e2Avg (patInd S' [pts.getD i.val (0, 0), pts.getD j.val (0, 0)])) := by
    have hsub_fin : ∀ (f : Nat → Nat → ℝ), ((List.range pts.length).map fun i => ((List.range (pts.length - (i + 1))).map fun d => -f i (i + 1 + d)).sum).sum =
        -(∑ i : Fin pts.length, ∑ j ∈ Finset.univ.filter (fun j : Fin pts.length => i < j), f i.val j.val) := fun f => by
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_neg_distrib, neg_inj]
      refine Finset.sum_nbij (fun d => if h : i.val + 1 + d < pts.length then ⟨i.val + 1 + d, h⟩ else i)
        (fun d hd => by
          have := Finset.mem_range.mp hd
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [dite_eq_left (by omega)]; exact show i.val < i.val + 1 + d by omega)
        (fun a ha b hb heq => by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; simp only [show i.val + 1 + a < pts.length by omega, show i.val + 1 + b < pts.length by omega, ↓reduceDIte, Fin.mk.injEq] at heq; omega)
        (fun j hj => ⟨j.val - (i.val + 1), Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; rw [Fin.lt_def] at this; omega), by have := (Finset.mem_filter.mp hj).2; rw [Fin.lt_def] at this; simp [show i.val + 1 + (j.val - (i.val + 1)) = j.val by omega, j.isLt]⟩)
        (fun d hd => by have := Finset.mem_range.mp hd; simp [show i.val + 1 + d < pts.length by omega])
    simpa [hpl, neg_mul] using hsub_fin (fun i j => ((lam * bv.getD i 0 * bv.getD j 0 : Int) : ℝ) * e2Avg (patInd S' [pts.getD i (0, 0), pts.getD j (0, 0)]))
  exact ⟨hst1, hb', by dsimp only [g] at hd; linarith⟩

private lemma foldG2dPN_sound {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R) :
    ∀ (ls : List (Nat × Int × List (Int × Int) × List Int)) (st : Bool × Int × Nat × Nat) (B : Nat),
      pnBounded B st.2.2 → B + ls.length * (4096 * 2 ^ 44) ≤ 2 ^ 64 →
      (foldG2dPN ls st).1 = true →
      pnBounded (B + ls.length * (4096 * 2 ^ 44)) (foldG2dPN ls st).2.2 ∧
      (((foldG2dPN ls st).2.1 - st.2.1 : Int) : ℝ) * (volume S').toReal + (pnDot (foldG2dPN ls st).2.2 (pairG S') - pnDot st.2.2 (pairG S')) ≤ 0 := by
  have hpqL := pairClassesPQ_len_eq
  have hrd_ne : (radDen : ℝ) ≠ 0 := radDen_pos_real.ne'
  intro ls; induction ls with
    | nil => intro st B hb _ _; exact ⟨by simpa [foldG2dPN] using hb, by simp [foldG2dPN]⟩
    | cons item rest ih =>
        rcases item with ⟨den, lam, pts, bv⟩; intro st B hb hsum hok
        rw [foldG2dPN] at hok ⊢; rw [List.length_cons, Nat.succ_mul] at hsum ⊢
        set ptsR := pts.map (grid2dPt den)
        set d2 : Int := (den : Int) * (den : Int)
        have hkf_g : ∀ (ys : List (Nat × Int × List (Int × Int) × List Int)) (s : Int) (pn : Nat × Nat), (foldG2dPN ys (false, s, pn)).1 = false := by
          intro ys; induction ys with | nil => intro _ _; rfl | cons x yr ihy =>
            rcases x with ⟨d', l', p', b'⟩; intro s pn; rw [foldG2dPN]; simp only [Bool.false_and]
            have h1 := foldl_nested_false
              (fun i stJ d =>
                let j := i + 1 + d; let pi := p'.getD i (0, 0); let pj := p'.getD j (0, 0)
                let bi := b'.getD i 0; let bj := b'.getD j 0
                let dx := pi.1 - pj.1; let dy := pi.2 - pj.2; let s2 := dx * dx + dy * dy
                let idx := pqIdx ((s2 * (radDen : Int)) / ((d' : Int) * (d' : Int))) 0
                (stJ.1 && decide (0 < s2) && (s2 * (radDen : Int)) % ((d' : Int) * (d' : Int)) == 0 && decide (0 ≤ idx),
                 if 0 ≤ idx then addLanePN stJ.2 idx.toNat (-(l' * bi * bj)) else stJ.2))
              (fun _ _ _ => rfl) p'.length pn
            rw [h1]; exact ihy _ _
        set okLen := st.1 && decide (0 < den ∧ 0 ≤ lam ∧ lam < 1 <<< 44 ∧ pts.length == bv.length ∧ pts.length < 64) &&
            bv.all (fun b => b == -1 || b == 1) && pts.all (fun p => decide (p.1 * p.1 + p.2 * p.2 ≤ 25 * (den : Int) * (den : Int)))
        set s1 := bv.foldl (fun s b => if b == -1 then s - lam else s) st.2.1
        set idxFn : Nat → Nat → Int := fun i j =>
          let pi := pts.getD i (0, 0); let pj := pts.getD j (0, 0)
          pqIdx ((((pi.1 - pj.1) * (pi.1 - pj.1) + (pi.2 - pj.2) * (pi.2 - pj.2)) * (radDen : Int)) / d2) 0
        set okFn : Nat → Nat → Bool := fun i j =>
          let pi := pts.getD i (0, 0); let pj := pts.getD j (0, 0)
          let s2 := (pi.1 - pj.1) * (pi.1 - pj.1) + (pi.2 - pj.2) * (pi.2 - pj.2)
          decide (0 < s2) && (s2 * (radDen : Int)) % d2 == 0 && decide (0 ≤ idxFn i j)
        have hres_eq : (List.range pts.length).foldl (fun stI i =>
            let pi := pts.getD i (0, 0); let bi := bv.getD i 0
            (List.range (pts.length - (i + 1))).foldl (fun stJ d =>
              let j := i + 1 + d; let pj := pts.getD j (0, 0); let bj := bv.getD j 0
              let dx := pi.1 - pj.1; let dy := pi.2 - pj.2; let s2 := dx * dx + dy * dy
              let idx := pqIdx ((s2 * (radDen : Int)) / d2) 0
              (stJ.1 && decide (0 < s2) && (s2 * (radDen : Int)) % d2 == 0 && decide (0 ≤ idx),
               if 0 ≤ idx then addLanePN stJ.2 idx.toNat (-(lam * bi * bj)) else stJ.2)) stI) (okLen, st.2.2) =
          (List.range pts.length).foldl (fun stI i => (List.range (pts.length - (i + 1))).foldl (fun stJ d =>
            let j := i + 1 + d
            (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2)) stI) (okLen, st.2.2) := by
          congr 1; funext stI i; dsimp only; congr 1; funext stJ d; dsimp only [okFn, idxFn]; simp only [Bool.and_assoc]
        have hr1 : ((List.range pts.length).foldl (fun stI i => (List.range (pts.length - (i + 1))).foldl (fun stJ d =>
            let j := i + 1 + d
            (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2)) stI) (okLen, st.2.2)).1 = true := by
          have hok' := hok; dsimp only at hok'; rw [hres_eq] at hok'
          cases h : ((List.range pts.length).foldl _ (okLen, st.2.2)).1
          · rw [h, hkf_g] at hok'; exact absurd hok' Bool.false_ne_true
          · rfl
        have hl : okLen = true := by
          cases h : okLen
          · rw [h] at hr1
            have hf := foldl_nested_false
              (fun i stJ d => let j := i + 1 + d; (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2))
              (fun _ _ _ => rfl) pts.length st.2.2
            exact absurd (hf.symm.trans hr1) Bool.false_ne_true
          · rfl
        dsimp only [okLen] at hl; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul] at hl
        obtain ⟨⟨⟨_, ⟨hden, hlam, hlam_b, hpbl, hp64⟩⟩, hbv⟩, hpt_bd⟩ := hl
        have hhd := hm_pair_fold_sound hR hSm hSsub pts.length lam ptsR bv idxFn okFn (okLen, st.2.2) B hp64 hlam hlam_b (by simp [ptsR]) hpbl.symm hbv
          (fun q hq => by
            rcases List.mem_map.mp hq with ⟨xy, hxy, rfl⟩
            have h1 := grid2dPt_sqDist hden xy (0, 0); have h2 := hpt_bd xy hxy
            have h0 : grid2dPt den (0, 0) = (0, 0) := by simp [grid2dPt]
            rw [h0] at h1; have hdenR : (0 : ℝ) < (den : ℝ) ^ 2 := by positivity
            have h2R : ((xy.1 * xy.1 + xy.2 * xy.2 : Int) : ℝ) ≤ 25 * (den : ℝ) ^ 2 := by
              have h2' : ((xy.1 * xy.1 + xy.2 * xy.2 : Int) : ℝ) ≤ ((25 * (den : Int) * (den : Int) : Int) : ℝ) := by exact_mod_cast h2
              push_cast at h2' ⊢; clear * - h2'; linarith
            simp only [sub_zero] at h1; clear * - h1 h2R hdenR; nlinarith)
          (fun i hi j hj _ hokij => by
            dsimp only [okFn, idxFn] at hokij ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokij
            set pi := pts.getD i (0, 0); set pj := pts.getD j (0, 0); set s2 := (pi.1 - pj.1) * (pi.1 - pj.1) + (pi.2 - pj.2) * (pi.2 - pj.2)
            set idx := pqIdx ((s2 * (radDen : Int)) / d2) 0 with hidx_def
            have hnn' : 0 ≤ pqIdx ((s2 * (radDen : Int)) / d2) 0 := hidx_def ▸ hokij.2
            obtain ⟨_, hlt, hget⟩ := pqIdxAux_eq pairClassesPQ 0 _ 0 idx.toNat
              (by rw [show idx = pqIdx _ 0 from hidx_def]; exact (Int.toNat_of_nonneg hnn').symm)
            rw [Nat.zero_add, hpqL] at hlt; rw [Nat.sub_zero] at hget
            refine ⟨hokij.2, hlt, ?_⟩
            have hsq : sqDist2 (ptsR.getD i (0, 0)) (ptsR.getD j (0, 0)) =
                (((pairClassesPQ.getD idx.toNat (0, 0)).1 : ℝ) + ((pairClassesPQ.getD idx.toNat (0, 0)).2 : ℝ) * Real.sqrt 33) / (radDen : ℝ) := by
              rw [hget]; dsimp only [ptsR]
              rw [list_getD_eq_getElem _ _ (by simp; exact hi), list_getD_eq_getElem _ _ (by simp; exact hj), List.getElem_map, List.getElem_map,
                ← list_getD_eq_getElem pts (0, 0) hi, ← list_getD_eq_getElem pts (0, 0) hj]
              have hgd := grid2dPt_sqDist hden pi pj
              have hq : s2 * (radDen : Int) = d2 * (s2 * (radDen : Int) / d2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hokij.1.2)).symm
              have hqR : (s2 : ℝ) * (radDen : ℝ) = (den : ℝ) ^ 2 * ((s2 * (radDen : Int) / d2 : Int) : ℝ) := by
                have : ((s2 * (radDen : Int) : Int) : ℝ) = ((d2 * (s2 * (radDen : Int) / d2) : Int) : ℝ) := by exact_mod_cast hq
                dsimp only [d2] at this; push_cast at this; linarith
              have hdR : (0 : ℝ) < (den : ℝ) ^ 2 := by positivity
              simp only [Int.cast_zero, zero_mul, add_zero]
              dsimp only [pi, pj] at hgd
              have hs2R : (((pi.1 - pj.1) * (pi.1 - pj.1) + (pi.2 - pj.2) * (pi.2 - pj.2) : Int) : ℝ) = (s2 : ℝ) := rfl
              rw [hs2R] at hgd
              clear * - hgd hqR hdR hrd_ne
              field_simp [hrd_ne]
              have hlin : (den : ℝ) ^ 2 * (sqDist2 (grid2dPt den (pts.getD i (0, 0))) (grid2dPt den (pts.getD j (0, 0))) * (radDen : ℝ)) =
                  (den : ℝ) ^ 2 * ((s2 * (radDen : Int) / d2 : Int) : ℝ) := by
                linear_combination (radDen : ℝ) * hgd + hqR
              exact mul_left_cancel₀ hdR.ne' hlin
            exact pair_e2Avg_of_pq (by clear * - hlt hpqL; omega) hsq)
          hb (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) B) hsum) hr1
        dsimp only at hok hhd ⊢
        have hre : B + 4096 * 2 ^ 44 + rest.length * (4096 * 2 ^ 44) = B + (rest.length * (4096 * 2 ^ 44) + 4096 * 2 ^ 44) :=
          by rw [Nat.add_comm (rest.length * _) (4096 * _), Nat.add_assoc]
        obtain ⟨hb2, hd2⟩ := ih _ (B + 4096 * 2 ^ 44) (by rw [hres_eq]; exact hhd.2.1) (hre.symm ▸ hsum) hok
        refine ⟨hre ▸ hb2, ?_⟩
        have hs1 : s1 - st.2.1 = bv.foldl (fun s b => if b == -1 then s - lam else s) 0 := by
          dsimp only [s1]; rw [foldl_neg_int, foldl_neg_int]; clear * -; omega
        have hs1R : ((s1 - st.2.1 : Int) : ℝ) = ((bv.foldl (fun s b => if b == -1 then s - lam else s) 0 : Int) : ℝ) := by exact_mod_cast hs1
        have hhd2 := hhd.2.2; rw [← hres_eq, ← hs1R] at hhd2
        dsimp only at hhd2 hd2 ⊢; push_cast at hhd2 hd2 ⊢; linarith [hhd2, hd2]

private lemma foldT7PN_sound {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R) :
    ∀ (ls : List (Nat × Nat × Nat × Int × List Int)) (st : Bool × Int × Nat × Nat) (B : Nat),
      pnBounded B st.2.2 → B + ls.length * (4096 * 2 ^ 44) ≤ 2 ^ 64 →
      (foldT7PN ls st).1 = true →
      pnBounded (B + ls.length * (4096 * 2 ^ 44)) (foldT7PN ls st).2.2 ∧
      (((foldT7PN ls st).2.1 - st.2.1 : Int) : ℝ) * (volume S').toReal + (pnDot (foldT7PN ls st).2.2 (pairG S') - pnDot st.2.2 (pairG S')) ≤ 0 := by
  have hpqL := pairClassesPQ_len_eq
  have hrd_ne : (radDen : ℝ) ≠ 0 := radDen_pos_real.ne'
  intro ls; induction ls with
    | nil => intro st B hb _ _; exact ⟨by simpa [foldT7PN] using hb, by simp [foldT7PN]⟩
    | cons item rest ih =>
        rcases item with ⟨r1, r2, den, lam, bv⟩; intro st B hb hsum hok
        rw [foldT7PN] at hok ⊢; rw [List.length_cons, Nat.succ_mul] at hsum ⊢
        set ptsR := (List.range 7).map fun i => if h : i < 7 then tri7Pt r1 r2 den ⟨i, h⟩ else (0, 0)
        set d2 : Int := (den : Int) * (den : Int)
        have hkf_t : ∀ (ys : List (Nat × Nat × Nat × Int × List Int)) (s : Int) (pn : Nat × Nat), (foldT7PN ys (false, s, pn)).1 = false := by
          intro ys; induction ys with | nil => intro _ _; rfl | cons x yr ihy =>
            rcases x with ⟨a, b, c, d', e⟩; intro s pn; rw [foldT7PN]; simp only [Bool.false_and]
            have h1 := foldl_nested_false
              (fun i stJ d =>
                let j := i + 1 + d; let bi := e.getD i 0; let bj := e.getD j 0
                let s2 := tri7SqNum a b i j; let idx := pqIdx ((s2 * (radDen : Int)) / ((c : Int) * (c : Int))) 0
                (stJ.1 && decide (0 < s2) && (s2 * (radDen : Int)) % ((c : Int) * (c : Int)) == 0 && decide (0 ≤ idx),
                 if 0 ≤ idx then addLanePN stJ.2 idx.toNat (-(d' * bi * bj)) else stJ.2))
              (fun _ _ _ => rfl) 7 pn
            rw [h1]; exact ihy _ _
        set okLen := st.1 && decide (0 < den ∧ 0 ≤ lam ∧ lam < 1 <<< 44 ∧ bv.length == 7 ∧ r1 ≤ 5 * den ∧ r2 ≤ 5 * den) &&
            bv.all (fun b => b == -1 || b == 1)
        set s1 := bv.foldl (fun s b => if b == -1 then s - lam else s) st.2.1
        set idxFn : Nat → Nat → Int := fun i j => pqIdx ((tri7SqNum r1 r2 i j * (radDen : Int)) / d2) 0
        set okFn : Nat → Nat → Bool := fun i j =>
          let s2 := tri7SqNum r1 r2 i j
          decide (0 < s2) && (s2 * (radDen : Int)) % d2 == 0 && decide (0 ≤ idxFn i j)
        have hres_eq : (List.range 7).foldl (fun stI i => (List.range (7 - (i + 1))).foldl (fun stJ d =>
            let j := i + 1 + d; let s2 := tri7SqNum r1 r2 i j
            (stJ.1 && decide (0 < s2) && (s2 * (radDen : Int)) % d2 == 0 && decide (0 ≤ idxFn i j),
             if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2)) stI) (okLen, st.2.2) =
          (List.range 7).foldl (fun stI i => (List.range (7 - (i + 1))).foldl (fun stJ d =>
            let j := i + 1 + d
            (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2)) stI) (okLen, st.2.2) := by
          congr 1; funext stI i; congr 1; funext stJ d; dsimp only [okFn]; simp only [Bool.and_assoc]
        have hr1 : ((List.range 7).foldl (fun stI i => (List.range (7 - (i + 1))).foldl (fun stJ d =>
            let j := i + 1 + d
            (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2)) stI) (okLen, st.2.2)).1 = true := by
          dsimp only at hok; rw [hres_eq] at hok
          cases h : ((List.range 7).foldl _ (okLen, st.2.2)).1
          · rw [h, hkf_t] at hok; exact absurd hok Bool.false_ne_true
          · rfl
        have hl : okLen = true := by
          cases h : okLen
          · rw [h] at hr1
            have hf := foldl_nested_false
              (fun i stJ d => let j := i + 1 + d; (stJ.1 && okFn i j, if 0 ≤ idxFn i j then addLanePN stJ.2 (idxFn i j).toNat (-(lam * bv.getD i 0 * bv.getD j 0)) else stJ.2))
              (fun _ _ _ => rfl) 7 st.2.2
            exact absurd (hf.symm.trans hr1) Bool.false_ne_true
          · rfl
        dsimp only [okLen] at hl; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul] at hl
        obtain ⟨⟨_, ⟨hden, hlam, hlam_b, hbl, hr1_b, hr2_b⟩⟩, hbv⟩ := hl
        have hhd := hm_pair_fold_sound hR hSm hSsub 7 lam ptsR bv idxFn okFn (okLen, st.2.2) B (by omega) hlam hlam_b (by simp [ptsR]) hbl hbv
          (fun q hq => by
            rcases List.mem_map.mp hq with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; rw [dite_eq_left hi]
            have hr1R : (r1 : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hr1_b
            have hr2R : (r2 : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hr2_b
            have h0 : tri7Pt r1 r2 den ⟨0, by omega⟩ = (0, 0) := rfl
            by_cases hi0 : i = 0
            · subst hi0; rw [h0]; unfold sqDist2; norm_num
            · have htd := tri7Pt_sqDist (r1 := r1) (r2 := r2) hden ⟨0, by omega⟩ ⟨i, hi⟩ (by simp [Fin.lt_def]; omega)
              rw [h0] at htd; have hdenR : (0 : ℝ) < (den : ℝ) ^ 2 := by positivity
              have hsym : sqDist2 (tri7Pt r1 r2 den ⟨i, hi⟩) (0, 0) = sqDist2 (0, 0) (tri7Pt r1 r2 den ⟨i, hi⟩) := by unfold sqDist2; ring
              rw [hsym]; unfold tri7SqNum at htd; simp only [↓reduceIte] at htd
              split_ifs at htd <;> (push_cast at htd; clear * - htd hr1R hr2R hdenR; nlinarith))
          (fun i hi j hj hij hokij => by
            dsimp only [okFn, idxFn] at hokij ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hokij
            set s2 := tri7SqNum r1 r2 i j; set idx := pqIdx ((s2 * (radDen : Int)) / d2) 0 with hidx_def
            have hnn' : 0 ≤ pqIdx ((s2 * (radDen : Int)) / d2) 0 := hidx_def ▸ hokij.2
            obtain ⟨_, hlt, hget⟩ := pqIdxAux_eq pairClassesPQ 0 _ 0 idx.toNat
              (by rw [show idx = pqIdx _ 0 from hidx_def]; exact (Int.toNat_of_nonneg hnn').symm)
            rw [Nat.zero_add, hpqL] at hlt; rw [Nat.sub_zero] at hget
            refine ⟨hokij.2, hlt, ?_⟩
            have hsq : sqDist2 (ptsR.getD i (0, 0)) (ptsR.getD j (0, 0)) =
                (((pairClassesPQ.getD idx.toNat (0, 0)).1 : ℝ) + ((pairClassesPQ.getD idx.toNat (0, 0)).2 : ℝ) * Real.sqrt 33) / (radDen : ℝ) := by
              rw [hget]; dsimp only [ptsR]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some, dite_eq_left hi, dite_eq_left hj]
              have htd := tri7Pt_sqDist (r1 := r1) (r2 := r2) hden ⟨i, hi⟩ ⟨j, hj⟩ (by simpa [Fin.lt_def])
              have hq : s2 * (radDen : Int) = d2 * (s2 * (radDen : Int) / d2) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hokij.1.2)).symm
              have hqR : (s2 : ℝ) * (radDen : ℝ) = (den : ℝ) ^ 2 * ((s2 * (radDen : Int) / d2 : Int) : ℝ) := by
                have : ((s2 * (radDen : Int) : Int) : ℝ) = ((d2 * (s2 * (radDen : Int) / d2) : Int) : ℝ) := by exact_mod_cast hq
                dsimp only [d2] at this; push_cast at this; linarith
              have hdR : (0 : ℝ) < (den : ℝ) ^ 2 := by positivity
              simp only [Int.cast_zero, zero_mul, add_zero]
              clear * - htd hqR hdR hrd_ne
              field_simp [hrd_ne]; nlinarith
            exact pair_e2Avg_of_pq (by clear * - hlt hpqL; omega) hsq)
          hb (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) B) hsum) hr1
        dsimp only at hok hhd ⊢
        have hre : B + 4096 * 2 ^ 44 + rest.length * (4096 * 2 ^ 44) = B + (rest.length * (4096 * 2 ^ 44) + 4096 * 2 ^ 44) :=
          by rw [Nat.add_comm (rest.length * _) (4096 * _), Nat.add_assoc]
        obtain ⟨hb2, hd2⟩ := ih _ (B + 4096 * 2 ^ 44) (by rw [hres_eq]; exact hhd.2.1) (hre.symm ▸ hsum) hok
        refine ⟨hre ▸ hb2, ?_⟩
        have hs1 : s1 - st.2.1 = bv.foldl (fun s b => if b == -1 then s - lam else s) 0 := by
          dsimp only [s1]; rw [foldl_neg_int, foldl_neg_int]; clear * -; omega
        have hs1R : ((s1 - st.2.1 : Int) : ℝ) = ((bv.foldl (fun s b => if b == -1 then s - lam else s) 0 : Int) : ℝ) := by exact_mod_cast hs1
        have hhd2 := hhd.2.2; rw [← hres_eq, ← hs1R] at hhd2
        dsimp only at hhd2 hd2 ⊢; push_cast at hhd2 hd2 ⊢; linarith [hhd2, hd2]

private lemma pairsAndHm_lincomb (V sv s0 s1 s2 sg st p0 p1 p2 d0 d1 d2 dg dt dc zc d01 d02 d0g d0t dAll drn : ℝ)
    (h0 : d0 = p0) (h1 : d1 = p1) (h2 : d2 = p2)
    (hg : sg * V + (dg - 0) ≤ 0) (ht : st * V + (dt - 0) ≤ 0) (hc : dc = zc)
    (e1 : d01 = d0 + d1) (e2 : d02 = d01 + d2) (e3 : d0g = d02 + dg) (e4 : d0t = d0g + dt) (e5 : dAll = d0t + drn)
    (hn : drn = -dc) (hz : dAll = 0) (hs : sv = s0 + s1 + s2 + sg + st) :
    sv * V + zc ≤ s0 * V + p0 + (s1 * V + p1) + (s2 * V + p2) := by rw [hs]; linarith

private lemma pairsAndHmOk_parts :
    (foldProbePN coordsP0 pairsP0).1 = true ∧
    (foldProbePN coordsP1 pairsP1).1 = true ∧
    (foldProbePN coordsP2 pairsP2).1 = true ∧
    (foldG2dPN auxGrid2d (true, 0, 0, 0)).1 = true ∧
    (foldT7PN auxTri7 (true, 0, 0, 0)).1 = true ∧
    (singP0.foldl (· + ·) 0 + singP1.foldl (· + ·) 0 + singP2.foldl (· + ·) 0 +
      (foldG2dPN auxGrid2d (true, 0, 0, 0)).2.1 + (foldT7PN auxTri7 (true, 0, 0, 0)).2.1 = kTotalInt ∧
     vInt.sum = kTotalInt ∧ pairClassesPQ.length = 108 ∧ cInInt.length = 108 ∧
     pairsP0.length < 4096 ∧ pairsP1.length < 4096 ∧ pairsP2.length < 4096 ∧
     auxGrid2d.length < 64 ∧ auxTri7.length < 64) ∧
    (∀ v ∈ cInInt, v.natAbs < 2 ^ 44) ∧
    (foldProbePN coordsP0 pairsP0).2.1 + (foldProbePN coordsP1 pairsP1).2.1 + (foldProbePN coordsP2 pairsP2).2.1 +
      (foldG2dPN auxGrid2d (true, 0, 0, 0)).2.2.1 + (foldT7PN auxTri7 (true, 0, 0, 0)).2.2.1 + (listToPN cInInt 0 (0, 0)).2 =
    (foldProbePN coordsP0 pairsP0).2.2 + (foldProbePN coordsP1 pairsP1).2.2 + (foldProbePN coordsP2 pairsP2).2.2 +
      (foldG2dPN auxGrid2d (true, 0, 0, 0)).2.2.2 + (foldT7PN auxTri7 (true, 0, 0, 0)).2.2.2 + (listToPN cInInt 0 (0, 0)).1 := by
  have hok := pairsAndHmOk
  unfold checkPairsAndHmOk at hok
  obtain ⟨k1, hpn_eq_b⟩ := (Bool.and_eq_true _ _).mp hok
  obtain ⟨k2, hokLt_drop⟩ := (Bool.and_eq_true _ _).mp k1
  obtain ⟨k3, hcin_w⟩ := (Bool.and_eq_true _ _).mp k2
  obtain ⟨k4, hdims⟩ := (Bool.and_eq_true _ _).mp k3
  obtain ⟨k5, hrt⟩ := (Bool.and_eq_true _ _).mp k4
  obtain ⟨k6, hrg⟩ := (Bool.and_eq_true _ _).mp k5
  obtain ⟨k7, hr2⟩ := (Bool.and_eq_true _ _).mp k6
  obtain ⟨hr0, hr1⟩ := (Bool.and_eq_true _ _).mp k7
  exact ⟨hr0, hr1, hr2, hrg, hrt, of_decide_eq_true hdims,
    fun v hv => by have := of_decide_eq_true (List.all_eq_true.mp hcin_w v hv); simpa [Nat.shiftLeft_eq] using this,
    beq_iff_eq.mp hpn_eq_b⟩

private lemma pairsAndHm_combine (g : Nat → ℝ) (V sv s0 s1 s2 sg st p0 p1 p2 zc : ℝ)
    (n0 n1 n2 ng nt : Nat) (r0 r1 r2 rg2 rt2 rc : Nat × Nat)
    (hp0L : n0 < 4096) (hp1L : n1 < 4096) (hp2L : n2 < 4096) (hgL : ng < 64) (htL : nt < 64)
    (hb0 : pnBounded (1 + n0 * 2 ^ 44) r0) (hd0 : pnDot r0 g = p0)
    (hb1 : pnBounded (1 + n1 * 2 ^ 44) r1) (hd1 : pnDot r1 g = p1)
    (hb2 : pnBounded (1 + n2 * 2 ^ 44) r2) (hd2 : pnDot r2 g = p2)
    (hbg : pnBounded (1 + ng * (4096 * 2 ^ 44)) rg2) (hdg : sg * V + (pnDot rg2 g - 0) ≤ 0)
    (hbt : pnBounded (1 + nt * (4096 * 2 ^ 44)) rt2) (hdt : st * V + (pnDot rt2 g - 0) ≤ 0)
    (hbc : pnBounded (1 + 108 * 2 ^ 44) rc) (hdc : pnDot rc g = zc)
    (hpn_eq : r0.1 + r1.1 + r2.1 + rg2.1 + rt2.1 + rc.2 = r0.2 + r1.2 + r2.2 + rg2.2 + rt2.2 + rc.1)
    (hsTotR : sv = s0 + s1 + s2 + sg + st) :
    sv * V + zc ≤ s0 * V + p0 + (s1 * V + p1) + (s2 * V + p2) := by
  have hrc_swap : pnBounded (1 + 108 * 2 ^ 44) (rc.2, rc.1) := ⟨hbc.2.1, hbc.1, fun i hi => ⟨(hbc.2.2 i hi).2, (hbc.2.2 i hi).1⟩⟩
  have hbd_all : (1 + n0 * 2 ^ 44) + (1 + n1 * 2 ^ 44) + (1 + n2 * 2 ^ 44) +
      (1 + ng * (4096 * 2 ^ 44)) + (1 + nt * (4096 * 2 ^ 44)) + (1 + 108 * 2 ^ 44) ≤ 2 ^ 64 := by
    have a0 := Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ 44) hp0L.le) 1
    have a1 := Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ 44) hp1L.le) 1
    have a2 := Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ 44) hp2L.le) 1
    have ag := Nat.add_le_add_left (Nat.mul_le_mul_right (4096 * 2 ^ 44) hgL.le) 1
    have at_ := Nat.add_le_add_left (Nat.mul_le_mul_right (4096 * 2 ^ 44) htL.le) 1
    have hc : (1 + 4096 * 2 ^ 44) + (1 + 4096 * 2 ^ 44) + (1 + 4096 * 2 ^ 44) +
        (1 + 64 * (4096 * 2 ^ 44)) + (1 + 64 * (4096 * 2 ^ 44)) + (1 + 108 * 2 ^ 44) ≤ 2 ^ 64 := by decide
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a0 a1) a2) ag) at_) _) hc
  have h1234 := Nat.le_trans (Nat.le_add_right _ _) hbd_all
  have h123 := Nat.le_trans (Nat.le_add_right _ _) h1234
  have h12 := Nat.le_trans (Nat.le_add_right _ _) h123
  have h1 := Nat.le_trans (Nat.le_add_right _ _) h12
  have ha01 := pnBounded_add hb0 hb1 h1 g
  have ha02 := pnBounded_add ha01.1 hb2 h12 g
  have ha0g := pnBounded_add ha02.1 hbg h123 g
  have ha0t := pnBounded_add ha0g.1 hbt h1234 g
  have haAll := pnBounded_add ha0t.1 hrc_swap hbd_all g
  have hrc_neg : pnDot (rc.2, rc.1) g = -pnDot rc g := by unfold pnDot; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
  have htot0 : pnDot (r0.1 + r1.1 + r2.1 + rg2.1 + rt2.1 + rc.2, r0.2 + r1.2 + r2.2 + rg2.2 + rt2.2 + rc.1) g = 0 := by
    unfold pnDot; rw [hpn_eq]; simp
  exact pairsAndHm_lincomb V sv s0 s1 s2 sg st p0 p1 p2
    (pnDot r0 g) (pnDot r1 g) (pnDot r2 g) (pnDot rg2 g) (pnDot rt2 g) (pnDot rc g) zc
    _ _ _ _ _ (pnDot (rc.2, rc.1) g)
    hd0 hd1 hd2 hdg hdt hdc ha01.2 ha02.2 ha0g.2 ha0t.2 haAll.2 hrc_neg htot0 hsTotR

theorem pairsAndHm_sound {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R) :
    (vInt.sum : ℝ) * (volume S').toReal +
    (List.zipWith (fun pq (c : Int) => (c : ℝ) * radAutocorr2 (ind2 S') (pqRadius pq)) pairClassesPQ cInInt).sum ≤
      ((spItemsOf 0 singP0 pairsP0 ++ spItemsOf 1 singP1 pairsP1 ++ spItemsOf 2 singP2 pairsP2).map
        fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
  obtain ⟨hr0, hr1, hr2, hrg, hrt, ⟨hsTot, hvSum, _, hcL, hp0L, hp1L, hp2L, hgL, htL⟩, hcin_wb, hpn_eq⟩ := pairsAndHmOk_parts
  obtain ⟨hb0, hd0⟩ := foldProbePN_sound S' coordsP0 pairsP0 hr0 hp0L
  obtain ⟨hb1, hd1⟩ := foldProbePN_sound S' coordsP1 pairsP1 hr1 hp1L
  obtain ⟨hb2, hd2⟩ := foldProbePN_sound S' coordsP2 pairsP2 hr2 hp2L
  have hcg64 : 1 + 64 * (4096 * 2 ^ 44) ≤ 2 ^ 64 := by decide
  obtain ⟨hbg, hdg⟩ := foldG2dPN_sound hR hSm hSsub auxGrid2d (true, 0, 0, 0) 1 (pnBounded_zero 1 (by decide))
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (4096 * 2 ^ 44) hgL.le) 1) hcg64) hrg
  obtain ⟨hbt, hdt⟩ := foldT7PN_sound hR hSm hSsub auxTri7 (true, 0, 0, 0) 1 (pnBounded_zero 1 (by decide))
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (4096 * 2 ^ 44) htL.le) 1) hcg64) hrt
  obtain ⟨hbc, hdc⟩ := listToPN_sound S' hcL hcin_wb
  have hz0 : pnDot (0, 0) (pairG S') = 0 := by simp [pnDot, laneGet]
  have hdg' := simp_hm_ineq hdg hz0
  have hdt' := simp_hm_ineq hdt hz0
  have hsing_sp : ∀ (p : Nat) (sing : List Int), sing.length = (probeCoords p).length →
      (((List.range (probeCoords p).length).map fun i => ((sing.getD i 0 : ℝ), [ptV2 ((probeCoords p).getD i (0,0,0,0))])).map
        fun it => it.1 * e2Avg (patInd S' it.2)).sum = (sing.sum : ℝ) * (volume S').toReal := fun p sing hsl => by
    rw [sum_map_single_e2Avg hSm, ← hsl, ← list_sum_range_getD 0 sing, int_cast_list_sum, List.map_map]; rfl
  have hsp_len : singP0.length = coordsP0.length ∧ singP1.length = coordsP1.length ∧ singP2.length = coordsP2.length := by decide
  rw [foldl_add_int, foldl_add_int, foldl_add_int, zero_add, zero_add, zero_add] at hsTot
  have hsTotR : (vInt.sum : ℝ) = (singP0.sum : ℝ) + (singP1.sum : ℝ) + (singP2.sum : ℝ) +
      ((foldG2dPN auxGrid2d (true, 0, 0, 0)).2.1 : ℝ) + ((foldT7PN auxTri7 (true, 0, 0, 0)).2.1 : ℝ) := by
    have : vInt.sum = singP0.sum + singP1.sum + singP2.sum + (foldG2dPN auxGrid2d (true, 0, 0, 0)).2.1 + (foldT7PN auxTri7 (true, 0, 0, 0)).2.1 := hvSum.trans hsTot.symm
    exact_mod_cast this
  unfold spItemsOf; simp only [List.map_append, List.sum_append]
  rw [hsing_sp 0 singP0 hsp_len.1, hsing_sp 1 singP1 hsp_len.2.1, hsing_sp 2 singP2 hsp_len.2.2]
  dsimp only [probeCoords]
  exact pairsAndHm_combine (pairG S') (volume S').toReal _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    hp0L hp1L hp2L hgL htL hb0 hd0 hb1 hd1 hb2 hd2 hbg hdg' hbt hdt' hbc hdc hpn_eq hsTotR

/-! ## 2. `spItemsOf_ok` & Transfer Pointwise Expansion / `e2Avg` Cancellation -/

theorem spItemsOf_ok (p : Nat) (hp : p < 3) (sing : List Int) (pairs : List (Nat × Nat × Int)) :
    PatItemsOk (spItemsOf p sing pairs) := by
  have hbd_v : ∀ v : Nat, sqDist2 (ptV2 ((probeCoords p).getD v (0,0,0,0))) (0, 0) ≤ 25 := fun v => by
    by_cases h : v < (probeCoords p).length
    · apply probePts_sqDist_le_25 p hp; rw [list_getD_eq_getElem _ _ h]; exact List.mem_map_of_mem (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; unfold ptV2 sqDist2; norm_num
  intro it hit; unfold spItemsOf at hit; rcases List.mem_append.mp hit with hs | hp'
  · rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
    exact ⟨by simp, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hbd_v i⟩
  · rcases List.mem_filterMap.mp hp' with ⟨⟨i, j, w⟩, _, hopt⟩
    dsimp only at hopt; by_cases hw : (w == 0) = true
    · rw [ite_eq_left hw] at hopt; cases hopt
    · rw [ite_eq_right hw] at hopt; cases hopt; exact ⟨by simp, fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exact hbd_v i; exact hbd_v j⟩

noncomputable def trSideItems (sideP : Nat) (u0 : List Nat) (posSgn : Bool) (tP tN : Nat) : List (ℝ × List (ℝ × ℝ)) :=
  let cs := probeCoords sideP
  let sym := applySym (probeNC sideP) (probeNL sideP) (probeSymC sideP)
  let pW := if posSgn then tP else tN; let nW := if posSgn then tN else tP
  monoItemsNZ (u0.map fun v => ptV2 (cs.getD v (0,0,0,0))) pW nW ++
  monoItemsNZ (u0.map fun v => ptV2 (cs.getD (sym v) (0,0,0,0))) pW nW

noncomputable def trItems (tr : Nat × Nat × List Nat × List Nat × Nat × Nat) : List (ℝ × List (ℝ × ℝ)) :=
  trSideItems tr.1 tr.2.2.1 true tr.2.2.2.2.1 tr.2.2.2.2.2 ++
  trSideItems tr.2.1 tr.2.2.2.1 false tr.2.2.2.2.1 tr.2.2.2.2.2

theorem trSide_eval_eq (S' : Set (ℝ × ℝ)) (tp sideP : Nat) (u0 : List Nat) (posSgn : Bool) (tP tN : Nat)
    (hside : sideP < 3) (hkl : u0.length ≤ 12) (hbd : ∀ v ∈ u0, v < (probeCoords sideP).length)
    (hwing : !(u0.any (fun i => decide (probeNC sideP ≤ i ∧ i < probeNC sideP + probeNL sideP)) &&
               u0.any (fun i => decide (probeNC sideP + probeNL sideP ≤ i))) = true)
    (htP : tP < 2 ^ (64 * 2 ^ u0.length)) (htN : tN < 2 ^ (64 * 2 ^ u0.length))
    (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    let mc := mcOf S' tp t θ refl; let ml := mlOf S' tp t θ refl; let mr := mrOf S' tp t θ refl
    let smc := symMcOf (probeSymC tp) mc; let nL := probeNL tp
    let pW := if posSgn then tP else tN; let nW := if posSgn then tN else tP
    ((trSideEvalC tp sideP u0 posSgn tP tN mc +
      trSideEvalCL tp sideP u0 posSgn tP tN ((mc <<< nL) ||| ml) +
      trSideEvalCL tp sideP u0 posSgn tP tN ((smc <<< nL) ||| mr) : Int) : ℝ) =
    if sideP = tp then
      2 * ((laneGet pW 0 : Int) - (laneGet nW 0 : Int) : ℝ) + evalPatItems S' (trSideItems sideP u0 posSgn tP tN) t θ refl
    else 0 := by
  dsimp only; by_cases hst : sideP = tp
  · subst tp; rw [ite_eq_left rfl]
    obtain ⟨hclen, hllen, hsym, hlOrd⟩ := probe_sym_lOrd_ok sideP hside
    set nC := probeNC sideP; set nL := probeNL sideP; set symC := probeSymC sideP; set sym := applySym nC nL symC
    set pW := if posSgn then tP else tN; set nW := if posSgn then tN else tP
    have hpW : pW < 2 ^ (64 * 2 ^ u0.length) := by cases posSgn <;> simpa [pW]
    have hnW : nW < 2 ^ (64 * 2 ^ u0.length) := by cases posSgn <;> simpa [nW]
    have hsym_invol : ∀ v < nC + nL + nL, sym (sym v) = v := fun v hv => by
      dsimp only [sym, applySym]; split_ifs with h1 h2 h3
      · exact (hsym v h1).2
      · have := (hsym v h1).1; omega
      · have := (hsym v h1).1; omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    have hsym_c : ∀ v < nC, sym v < nC := fun v hv => by dsimp only [sym, applySym]; rw [ite_eq_left hv]; exact (hsym v hv).1
    have hcb_C : ∀ xs : List Nat, (∀ v ∈ xs, v < nC) →
        compressBits xs (mcOf S' sideP t θ refl) = maskOfPts S' (xs.map fun v => ptV2 ((probeCoords sideP).getD v (0,0,0,0))) t θ refl := fun xs hxs => by
      apply Nat.eq_of_testBit_eq; intro k
      rw [testBit_compressBits, testBit_maskOfPts, List.length_map]
      by_cases hk : k < xs.length
      · rw [ite_eq_left hk, ite_eq_left hk, list_getD_eq_getElem _ _ hk, list_getD_eq_getElem _ _ (by simp; exact hk), List.getElem_map]
        have hv : xs[k] < probeNC sideP := hxs xs[k] (List.getElem_mem hk)
        unfold mcOf; rw [testBit_maskOfPts, show (mcPts sideP).length = probeNC sideP by simp [mcPts], ite_eq_left hv]
        simp only [mcPts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv, Option.map_some, Option.getD_some]
      · simp [hk]
    unfold trSideEvalC trSideEvalCL; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    unfold trSideItems evalPatItems; rw [List.map_append, List.sum_append]
    by_cases hC : (!(u0.any (fun v => decide (nC ≤ v ∧ v < nC + nL))) && !(u0.any (fun v => decide (nC + nL ≤ v)))) = true
    · simp only [nC, nL] at hC
      simp only [hC, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hC
      have huC : ∀ v ∈ u0, v < nC := fun v hv => by have := hclen ▸ hbd v hv; have := hC.1 v hv; have := hC.2 v hv; omega
      have hu1C : ∀ v ∈ u0.map sym, v < nC := fun v hv => by rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩; exact hsym_c w (huC w hw)
      rw [hcb_C u0 huC, hcb_C (u0.map sym) hu1C, add_zero, add_zero, evalMonoW_eq_zero_add_nz, evalMonoW_eq_zero_add_nz]
      push_cast
      rw [evalMonoWNZ_eq_patItems S' _ (by simpa using hkl) (by simpa using hpW) (by simpa using hnW),
          evalMonoWNZ_eq_patItems S' _ (by simpa using hkl) (by simpa using hpW) (by simpa using hnW)]
      have hmap : (u0.map sym).map (fun v => ptV2 ((probeCoords sideP).getD v (0,0,0,0))) =
          u0.map fun v => ptV2 ((probeCoords sideP).getD (sym v) (0,0,0,0)) := by rw [List.map_map]; rfl
      rw [hmap]; unfold evalPatItems; ring
    · have hCf := Bool.eq_false_iff.mpr hC
      simp only [nC, nL] at hCf
      simp only [hCf, Bool.false_eq_true, ↓reduceIte, zero_add]
      set hasL := u0.any (fun v => decide (nC ≤ v ∧ v < nC + nL))
      set tup := if hasL then u0 else u0.map sym
      have htup_bd : ∀ v ∈ tup, v < nC + nL := by
        dsimp only [tup]; split_ifs with hL
        · intro v hv; have := hclen ▸ hbd v hv; by_contra hge
          have hR : u0.any (fun i => decide (nC + nL ≤ i)) = true := List.any_eq_true.mpr ⟨v, hv, decide_eq_true (by omega)⟩
          simp [hL, hR, nC, nL] at hwing
        · intro v hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩; have := hclen ▸ hbd w hw
          dsimp only [sym, applySym]; split_ifs with hw1 hw2
          · exact Nat.lt_of_lt_of_le (hsym w hw1).1 (Nat.le_add_right _ _)
          · exfalso; exact hL (List.any_eq_true.mpr ⟨w, hw, decide_eq_true ⟨by omega, hw2⟩⟩)
          · omega
      have h0 := testBit_compressBits_CL S' hside t θ refl false tup htup_bd
      have h1 := testBit_compressBits_CL S' hside t θ refl true tup htup_bd
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
      rw [h0, h1, evalMonoW_eq_zero_add_nz, evalMonoW_eq_zero_add_nz]
      have htlen : tup.length = u0.length := by dsimp only [tup]; split_ifs <;> simp
      push_cast
      rw [evalMonoWNZ_eq_patItems S' _ (by simpa [htlen] using hkl) (by simpa [htlen] using hpW) (by simpa [htlen] using hnW),
          evalMonoWNZ_eq_patItems S' _ (by simpa [htlen] using hkl) (by simpa [htlen] using hpW) (by simpa [htlen] using hnW)]
      dsimp only [tup]; by_cases hL : hasL = true
      · simp only [hL, ↓reduceIte]; dsimp only [pW, nW]; unfold evalPatItems; ring
      · have hLf := Bool.eq_false_iff.mpr hL
        simp only [hLf, Bool.false_eq_true, ↓reduceIte]
        have hm1 : (u0.map sym).map (fun v => ptV2 ((probeCoords sideP).getD (sym v) (0,0,0,0))) =
            u0.map fun v => ptV2 ((probeCoords sideP).getD v (0,0,0,0)) := by
          rw [List.map_map]; refine List.map_congr_left fun v hv => by simp [Function.comp_apply, hsym_invol v (hclen ▸ hbd v hv)]
        have hm2 : (u0.map sym).map (fun v => ptV2 ((probeCoords sideP).getD v (0,0,0,0))) =
            u0.map fun v => ptV2 ((probeCoords sideP).getD (sym v) (0,0,0,0)) := by rw [List.map_map]; rfl
        dsimp only [sym, nC, nL, symC] at hm1 hm2
        dsimp only [sym, nC, nL, symC, pW, nW]
        rw [hm1, hm2]; unfold evalPatItems; ring
  · rw [ite_eq_right hst]; unfold trSideEvalC trSideEvalCL
    have hne1 : (sideP != tp) = true := bne_iff_ne.mpr hst
    have hne2 : (tp != sideP) = true := bne_iff_ne.mpr (Ne.symm hst)
    simp [hne1]

theorem trItems_ok_and_zero (S' : Set (ℝ × ℝ)) (tr : Nat × Nat × List Nat × List Nat × Nat × Nat)
    (hok : checkOneTrW tr = true) :
    PatItemsOk (trItems tr) ∧
    ((trItems tr).map fun it => it.1 * e2Avg (patInd S' it.2)).sum = 0 ∧
    tr.1 < 3 ∧ tr.2.1 < 3 ∧ tr.2.2.1.length ≤ 12 ∧ tr.2.2.2.1.length = tr.2.2.1.length ∧
    (∀ v ∈ tr.2.2.1, v < (probeCoords tr.1).length) ∧ (∀ v ∈ tr.2.2.2.1, v < (probeCoords tr.2.1).length) ∧
    !(tr.2.2.1.any (fun i => decide (probeNC tr.1 ≤ i ∧ i < probeNC tr.1 + probeNL tr.1)) &&
      tr.2.2.1.any (fun i => decide (probeNC tr.1 + probeNL tr.1 ≤ i))) = true ∧
    !(tr.2.2.2.1.any (fun i => decide (probeNC tr.2.1 ≤ i ∧ i < probeNC tr.2.1 + probeNL tr.2.1)) &&
      tr.2.2.2.1.any (fun i => decide (probeNC tr.2.1 + probeNL tr.2.1 ≤ i))) = true ∧
    tr.2.2.2.2.1 < 2 ^ (64 * 2 ^ tr.2.2.1.length) ∧ tr.2.2.2.2.2 < 2 ^ (64 * 2 ^ tr.2.2.1.length) := by
  have h1 := hok; unfold checkOneTrW at h1
  obtain ⟨c1, hd1⟩ := (Bool.and_eq_true _ _).mp h1
  obtain ⟨c2, hd2⟩ := (Bool.and_eq_true _ _).mp c1
  obtain ⟨c3, hpn_lt⟩ := (Bool.and_eq_true _ _).mp c2
  obtain ⟨c4, hwv⟩ := (Bool.and_eq_true _ _).mp c3
  obtain ⟨c5, hwu⟩ := (Bool.and_eq_true _ _).mp c4
  obtain ⟨c6, hcg_b⟩ := (Bool.and_eq_true _ _).mp c5
  obtain ⟨c7, hbdv_b⟩ := (Bool.and_eq_true _ _).mp c6
  obtain ⟨c8, hbdu_b⟩ := (Bool.and_eq_true _ _).mp c7
  obtain ⟨c9, hd3⟩ := (Bool.and_eq_true _ _).mp c8
  obtain ⟨hdims_b, hd4⟩ := (Bool.and_eq_true _ _).mp c9
  clear h1 c1 c2 c3 c4 c5 c6 c7 c8 c9 hd1 hd2 hd3 hd4
  obtain ⟨hpa, hpb, hkl⟩ := of_decide_eq_true hdims_b
  have hbdu : ∀ v ∈ tr.2.2.1, v < (probeCoords tr.1).length := fun v hv => of_decide_eq_true (List.all_eq_true.mp hbdu_b v hv)
  have hbdv : ∀ v ∈ tr.2.2.2.1, v < (probeCoords tr.2.1).length := fun v hv => of_decide_eq_true (List.all_eq_true.mp hbdv_b v hv)
  obtain ⟨hp_lt, hn_lt⟩ := of_decide_eq_true hpn_lt
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at hp_lt hn_lt
  obtain ⟨hcl, tc, θc, rc, hcm⟩ := exists_rigid2_of_checkPairListCong hcg_b
  simp only [List.length_map] at hcl
  obtain ⟨ta, θa, ra, ham⟩ := probe_sym_isom tr.1 hpa
  obtain ⟨tb, θb, rb, hbm⟩ := probe_sym_isom tr.2.1 hpb
  have hpt_bd : ∀ (p : Nat), p < 3 → ∀ (v : Nat), sqDist2 (ptV2 ((probeCoords p).getD v (0,0,0,0))) (0, 0) ≤ 25 := fun p hp v => by
    by_cases h : v < (probeCoords p).length
    · apply probePts_sqDist_le_25 p hp; rw [list_getD_eq_getElem _ _ h]; exact List.mem_map_of_mem (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; unfold ptV2 sqDist2; norm_num
  have hpok : PatItemsOk (trItems tr) := by
    intro it hit; unfold trItems trSideItems at hit; simp only [List.mem_append] at hit
    rcases hit with (a | b) | (c | d)
    · exact monoItemsNZ_ok (fun q hq => by rcases List.mem_map.mp hq with ⟨v, _, rfl⟩; exact hpt_bd tr.1 hpa v) _ _ it a
    · exact monoItemsNZ_ok (fun q hq => by rcases List.mem_map.mp hq with ⟨v, _, rfl⟩; exact hpt_bd tr.1 hpa _) _ _ it b
    · exact monoItemsNZ_ok (fun q hq => by rcases List.mem_map.mp hq with ⟨v, _, rfl⟩; exact hpt_bd tr.2.1 hpb v) _ _ it c
    · exact monoItemsNZ_ok (fun q hq => by rcases List.mem_map.mp hq with ⟨v, _, rfl⟩; exact hpt_bd tr.2.1 hpb _) _ _ it d
  have hneg : ∀ (pts : List (ℝ × ℝ)) (p n : Nat),
      ((monoItemsNZ pts n p).map fun it => it.1 * e2Avg (patInd S' it.2)).sum =
      -((monoItemsNZ pts p n).map fun it => it.1 * e2Avg (patInd S' it.2)).sum := fun pts p n => by
    have haux : ∀ (ks : List Nat) (f : Nat → ℝ), (ks.map fun s => -f s).sum = -(ks.map f).sum := fun ks f => by
      induction ks with
      | nil => simp
      | cons s r ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, neg_add]
    unfold monoItemsNZ; rw [List.map_map, List.map_map, ← haux]
    apply congrArg List.sum; refine List.map_congr_left fun s _ => ?_
    change (((laneGet n (s + 1) : Int) - (laneGet p (s + 1) : Int) : ℝ)) * e2Avg (patInd S' (subsetPts pts (s + 1))) =
      -((((laneGet p (s + 1) : Int) - (laneGet n (s + 1) : Int) : ℝ)) * e2Avg (patInd S' (subsetPts pts (s + 1))))
    push_cast; ring
  have hsa := e2Avg_monoItemsNZ_cong S' (u := tr.2.2.1.map fun v => ptV2 ((probeCoords tr.1).getD v (0,0,0,0)))
    (v := tr.2.2.1.map fun v => ptV2 ((probeCoords tr.1).getD (applySym (probeNC tr.1) (probeNL tr.1) (probeSymC tr.1) v) (0,0,0,0)))
    (by simp) (fun i hi => by
      simp at hi; rw [list_getD_eq_getElem _ _ (by simp; exact hi), list_getD_eq_getElem _ _ (by simp; exact hi), List.getElem_map, List.getElem_map]
      exact ham _ (hbdu _ (List.getElem_mem hi))) tr.2.2.2.2.1 tr.2.2.2.2.2
  have hsb := e2Avg_monoItemsNZ_cong S' (u := tr.2.2.2.1.map fun v => ptV2 ((probeCoords tr.2.1).getD v (0,0,0,0)))
    (v := tr.2.2.2.1.map fun v => ptV2 ((probeCoords tr.2.1).getD (applySym (probeNC tr.2.1) (probeNL tr.2.1) (probeSymC tr.2.1) v) (0,0,0,0)))
    (by simp) (fun i hi => by
      simp at hi; rw [list_getD_eq_getElem _ _ (by simp; exact hi), list_getD_eq_getElem _ _ (by simp; exact hi), List.getElem_map, List.getElem_map]
      exact hbm _ (hbdv _ (List.getElem_mem hi))) tr.2.2.2.2.1 tr.2.2.2.2.2
  have hab := e2Avg_monoItemsNZ_cong S' (u := tr.2.2.1.map fun v => ptV2 ((probeCoords tr.1).getD v (0,0,0,0)))
    (v := tr.2.2.2.1.map fun v => ptV2 ((probeCoords tr.2.1).getD v (0,0,0,0)))
    (by simp [hcl]) (fun i hi => by
      simp at hi; have := hcm i (by simp; exact hi)
      simpa [list_getD_eq_getElem, hi, show i < tr.2.2.2.1.length by omega] using this) tr.2.2.2.2.1 tr.2.2.2.2.2
  refine ⟨hpok, ?_, hpa, hpb, hkl, hcl.symm, hbdu, hbdv, hwu, hwv, hp_lt, hn_lt⟩
  unfold trItems trSideItems; simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.sum_append]
  rw [hneg _ tr.2.2.2.2.1 tr.2.2.2.2.2, hneg _ tr.2.2.2.2.1 tr.2.2.2.2.2]
  linarith

end C100a

