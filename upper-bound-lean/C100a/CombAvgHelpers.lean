module

public import C100a.SwarLeafSound
public import C100a.CombGeomCheck
public import C100a.E2Avg
import Mathlib.Tactic

/-!
# `e2Avg` Linearity, `maskOfPts`, `addLanePN`, and Transfer Cancellation (`C_100a v2.1`)
-/

@[expose] public section

namespace C100a

open MeasureTheory Real Set Finset
open scoped Classical

/-! ## 1. `e2Avg` Linearity, Integrability & Bounds -/

def PatItemsOk (M : List (ℝ × List (ℝ × ℝ))) : Prop :=
  ∀ it ∈ M, it.2 ≠ [] ∧ ∀ p ∈ it.2, sqDist2 p (0, 0) ≤ 25

noncomputable def evalPatItems (S' : Set (ℝ × ℝ)) (M : List (ℝ × List (ℝ × ℝ)))
    (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) : ℝ :=
  (M.map fun it => it.1 * patInd S' it.2 t θ refl).sum

lemma patInd_zero_outside {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSsub : S' ⊆ disk2 x₀ R) {ps : List (ℝ × ℝ)} (hne : ps ≠ [])
    (hbd : ∀ p ∈ ps, sqDist2 p (0, 0) ≤ 25) {t : ℝ × ℝ} (ht : t ∉ disk2 x₀ (R + 5))
    (θ : ℝ) (refl : Bool) : patInd S' ps t θ refl = 0 := by
  unfold patInd; split_ifs with h
  · exfalso; obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hne
    exact ht (sqDist2_of_add_lt hR (hSsub (h p hp)) (by rw [sqDist2_ortho2]; exact hbd p hp))
  · rfl

lemma evalPatItems_zero_outside {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSsub : S' ⊆ disk2 x₀ R) {M : List (ℝ × List (ℝ × ℝ))} (hM : PatItemsOk M)
    {t : ℝ × ℝ} (ht : t ∉ disk2 x₀ (R + 5)) (θ : ℝ) (refl : Bool) :
    evalPatItems S' M t θ refl = 0 := by
  unfold evalPatItems; refine List.sum_eq_zero fun v hv => ?_
  rcases List.mem_map.mp hv with ⟨it, hit, rfl⟩
  rw [patInd_zero_outside hR hSsub (hM it hit).1 (hM it hit).2 ht θ refl, mul_zero]

lemma integrable_evalPatItems_t {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R)
    {M : List (ℝ × List (ℝ × ℝ))} (hM : PatItemsOk M) (θ : ℝ) (refl : Bool) :
    Integrable (fun t : ℝ × ℝ => evalPatItems S' M t θ refl) volume := by
  induction M with
  | nil => simp [evalPatItems]
  | cons x xs ih =>
      have h1 := (integrable_patInd hR hSm hSsub (hM x (List.mem_cons_self ..)).1
        (hM x (List.mem_cons_self ..)).2 θ refl).const_mul x.1
      have h2 := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      have hfn : (fun t => evalPatItems S' (x :: xs) t θ refl) =
          (fun t => x.1 * patInd S' x.2 t θ refl) + (fun t => evalPatItems S' xs t θ refl) := by
        ext t; simp [evalPatItems]
      rw [hfn]; exact h1.add h2

lemma intervalIntegrable_patInd_θ {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R)
    {ps : List (ℝ × ℝ)} (hne : ps ≠ []) (hbd : ∀ p ∈ ps, sqDist2 p (0, 0) ≤ 25) (refl : Bool) :
    IntervalIntegrable (fun θ : ℝ => ∫ t : ℝ × ℝ, patInd S' ps t θ refl) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hmeas_prod : Measurable (fun q : ℝ × (ℝ × ℝ) => patInd S' ps q.2 q.1 refl) := by
    have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) | ∀ p ∈ ps, rigid2 q.2 q.1 refl p ∈ S'} := by
      clear hne hbd; induction ps with
      | nil => simp
      | cons p r ih =>
          have heq : {q : ℝ × (ℝ × ℝ) | ∀ q' ∈ p :: r, rigid2 q.2 q.1 refl q' ∈ S'} =
              ((fun q : ℝ × (ℝ × ℝ) => rigid2 q.2 q.1 refl p) ⁻¹' S') ∩ {q : ℝ × (ℝ × ℝ) | ∀ q' ∈ r, rigid2 q.2 q.1 refl q' ∈ S'} := by ext q; simp
          rw [heq]; exact (hSm.preimage (by unfold rigid2 ortho2; cases refl <;> fun_prop)).inter ih
    have hfn : (fun q : ℝ × (ℝ × ℝ) => patInd S' ps q.2 q.1 refl) =
        ({q : ℝ × (ℝ × ℝ) | ∀ p ∈ ps, rigid2 q.2 q.1 refl p ∈ S'}).indicator (fun _ => (1 : ℝ)) := by
      ext q; unfold patInd Set.indicator; simp
    rw [hfn]; exact measurable_const.indicator hset
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (volume (disk2 x₀ (R + 5))).toReal)).mono'
    hmeas_prod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => by unfold patInd; split_ifs <;> norm_num)]
  have hle_ind : ∫ t : ℝ × ℝ, patInd S' ps t θ refl ≤ ∫ t : ℝ × ℝ, (disk2 x₀ (R + 5)).indicator (fun _ => (1 : ℝ)) t := by
    refine integral_mono (integrable_patInd hR hSm hSsub hne hbd θ refl)
      ((integrable_indicator_iff (measurableSet_disk2 x₀ (R + 5))).mpr
        (integrableOn_const (hs := (volume_disk2_lt_top x₀ (by linarith)).ne))) fun t => ?_
    by_cases ht : t ∈ disk2 x₀ (R + 5)
    · rw [Set.indicator_of_mem ht]; unfold patInd; split_ifs <;> norm_num
    · rw [Set.indicator_of_notMem ht, patInd_zero_outside hR hSsub hne hbd ht θ refl]
  rwa [integral_indicator (measurableSet_disk2 x₀ (R + 5)), setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle_ind

lemma intervalIntegrable_evalPatItems_θ {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R)
    {M : List (ℝ × List (ℝ × ℝ))} (hM : PatItemsOk M) (refl : Bool) :
    IntervalIntegrable (fun θ => ∫ t : ℝ × ℝ, evalPatItems S' M t θ refl) volume 0 (2 * Real.pi) := by
  induction M with
  | nil => simp [evalPatItems]
  | cons x xs ih =>
      have hx := hM x (List.mem_cons_self ..)
      have hxs : PatItemsOk xs := fun y hy => hM y (List.mem_cons_of_mem _ hy)
      have hrew : (fun θ => ∫ t, evalPatItems S' (x :: xs) t θ refl) =
          fun θ => x.1 * (∫ t, patInd S' x.2 t θ refl) + (∫ t, evalPatItems S' xs t θ refl) := by
        ext θ
        have hcons : ∀ t, evalPatItems S' (x :: xs) t θ refl = x.1 * patInd S' x.2 t θ refl + evalPatItems S' xs t θ refl := fun _ => by
          simp only [evalPatItems, List.map_cons, List.sum_cons]
        simp_rw [hcons]
        rw [integral_add ((integrable_patInd hR hSm hSsub hx.1 hx.2 θ refl).const_mul x.1)
          (integrable_evalPatItems_t hR hSm hSsub hxs θ refl), integral_const_mul]
      rw [hrew]
      exact ((intervalIntegrable_patInd_θ hR hSm hSsub hx.1 hx.2 refl).const_mul x.1).add (ih hxs)

lemma e2Avg_evalPatItems {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R)
    {M : List (ℝ × List (ℝ × ℝ))} (hM : PatItemsOk M) :
    e2Avg (evalPatItems S' M) = (M.map fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
  induction M with
  | nil => unfold e2Avg evalPatItems; simp
  | cons x xs ih =>
      have hx := hM x (List.mem_cons_self ..)
      have hxs : PatItemsOk xs := fun y hy => hM y (List.mem_cons_of_mem _ hy)
      have hstep : ∀ refl, (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t, evalPatItems S' (x :: xs) t θ refl) =
          x.1 * (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t, patInd S' x.2 t θ refl) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t, evalPatItems S' xs t θ refl) := fun refl => by
        have hrew : (fun θ => ∫ t, evalPatItems S' (x :: xs) t θ refl) =
            fun θ => x.1 * (∫ t, patInd S' x.2 t θ refl) + (∫ t, evalPatItems S' xs t θ refl) := by
          ext θ
          have hcons : ∀ t, evalPatItems S' (x :: xs) t θ refl = x.1 * patInd S' x.2 t θ refl + evalPatItems S' xs t θ refl := fun _ => by
            simp only [evalPatItems, List.map_cons, List.sum_cons]
          simp_rw [hcons]
          rw [integral_add ((integrable_patInd hR hSm hSsub hx.1 hx.2 θ refl).const_mul x.1)
            (integrable_evalPatItems_t hR hSm hSsub hxs θ refl), integral_const_mul]
        rw [hrew, intervalIntegral.integral_add ((intervalIntegrable_patInd_θ hR hSm hSsub hx.1 hx.2 refl).const_mul x.1)
          (intervalIntegrable_evalPatItems_θ hR hSm hSsub hxs refl), intervalIntegral.integral_const_mul]
      have hih := ih hxs; unfold e2Avg at hih ⊢
      rw [hstep false, hstep true, List.map_cons, List.sum_cons, ← hih]; ring

lemma e2Avg_evalPatItems_le_const {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R)
    {M : List (ℝ × List (ℝ × ℝ))} (hM : PatItemsOk M) (B : ℝ)
    (hle : ∀ t θ refl, evalPatItems S' M t θ refl ≤ B) :
    (M.map fun it => it.1 * e2Avg (patInd S' it.2)).sum ≤ B * (volume (disk2 x₀ (R + 5))).toReal := by
  rw [← e2Avg_evalPatItems hR hSm hSsub hM]
  have hrhs_int : Integrable (fun t : ℝ × ℝ => (disk2 x₀ (R + 5)).indicator (fun _ => B) t) volume :=
    (integrable_indicator_iff (measurableSet_disk2 x₀ (R + 5))).mpr
      (integrableOn_const (hs := (volume_disk2_lt_top x₀ (by linarith)).ne))
  have ht_le : ∀ θ refl, (∫ t, evalPatItems S' M t θ refl) ≤ B * (volume (disk2 x₀ (R + 5))).toReal := fun θ refl => by
    have h1 := integral_mono (integrable_evalPatItems_t hR hSm hSsub hM θ refl) hrhs_int fun t => by
      by_cases ht : t ∈ disk2 x₀ (R + 5)
      · rw [Set.indicator_of_mem ht]; exact hle t θ refl
      · rw [Set.indicator_of_notMem ht, evalPatItems_zero_outside hR hSsub hM ht θ refl]
    rw [integral_indicator (measurableSet_disk2 x₀ (R + 5)), setIntegral_const, smul_eq_mul, Measure.real] at h1
    linarith
  have hθ_le : ∀ refl, (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t, evalPatItems S' M t θ refl) ≤
      (2 * Real.pi) * (B * (volume (disk2 x₀ (R + 5))).toReal) := fun refl => by
    have h1 := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (intervalIntegrable_evalPatItems_θ hR hSm hSsub hM refl) intervalIntegrable_const (fun θ _ => ht_le θ refl)
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  unfold e2Avg
  have hfin : (1 / (4 * Real.pi)) * ((2 * Real.pi) * (B * (volume (disk2 x₀ (R + 5))).toReal) +
      (2 * Real.pi) * (B * (volume (disk2 x₀ (R + 5))).toReal)) = B * (volume (disk2 x₀ (R + 5))).toReal := by
    field_simp [Real.pi_ne_zero]; ring
  exact (mul_le_mul_of_nonneg_left (add_le_add (hθ_le false) (hθ_le true)) (by positivity)).trans_eq hfin

/-! ## 2. `maskOfPts`, `subsetPts`, `evalMonoWNZ`, & Transfer Cancellation -/

def subsetPts (pts : List (ℝ × ℝ)) (k : Nat) : List (ℝ × ℝ) :=
  (List.range pts.length).filterMap fun i => if Nat.testBit k i then some (pts.getD i (0, 0)) else none

lemma maskOfPts_lt (S' : Set (ℝ × ℝ)) (pts : List (ℝ × ℝ)) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    maskOfPts S' pts t θ refl < 2 ^ pts.length := by
  unfold maskOfPts
  have hle : (∑ i ∈ Finset.range pts.length, if rigid2 t θ refl (pts.getD i (0, 0)) ∈ S' then 2 ^ i else 0) ≤
      ∑ i ∈ Finset.range pts.length, 2 ^ i := Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
  have hg : ∀ n, ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := fun n => by
    induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
  exact lt_of_le_of_lt hle (hg _)

lemma testBit_maskOfPts (S' : Set (ℝ × ℝ)) (pts : List (ℝ × ℝ)) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) (i : Nat) :
    Nat.testBit (maskOfPts S' pts t θ refl) i = if i < pts.length then decide (rigid2 t θ refl (pts.getD i (0, 0)) ∈ S') else false := by
  by_cases hi : i < pts.length
  · rw [ite_eq_left hi, Nat.testBit_eq_decide_div_mod_eq, maskOfPts, testBit_sum_pow2 _ pts.length i hi]
    simp only [List.getD_eq_getElem?_getD]; split_ifs <;> simp_all
  · rw [ite_eq_right hi]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (maskOfPts_lt S' pts t θ refl) (Nat.pow_le_pow_right (by omega) (by omega)))

lemma sub_maskOfPts_iff (S' : Set (ℝ × ℝ)) (pts : List (ℝ × ℝ)) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool)
    {k : Nat} (hk : k < 2 ^ pts.length) :
    ((k &&& maskOfPts S' pts t θ refl) == k) = true ↔
      ∀ p ∈ subsetPts pts k, rigid2 t θ refl p ∈ S' := by
  rw [testBit_sub_iff]; constructor
  · intro h p hp; unfold subsetPts at hp; rw [List.mem_filterMap] at hp
    rcases hp with ⟨i, hi, hopt⟩; rw [List.mem_range] at hi
    split_ifs at hopt with hbi
    · cases hopt; have := h i hbi; rwa [testBit_maskOfPts, ite_eq_left hi, decide_eq_true_eq] at this
  · intro h i hbi
    have hi : i < pts.length := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega : 0 < 2) (show pts.length ≤ i by omega))); simp [this] at hbi
    rw [testBit_maskOfPts, ite_eq_left hi, decide_eq_true_eq]
    exact h _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, by simp [hbi]⟩)

lemma subsetPts_ne_nil {pts : List (ℝ × ℝ)} {k : Nat} (hk : k < 2 ^ pts.length) (hne : k ≠ 0) :
    subsetPts pts k ≠ [] := by
  have hex : ∃ i, Nat.testBit k i = true := by
    by_contra h; push Not at h
    exact hne (Nat.eq_of_testBit_eq fun i => by rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (h i))
  obtain ⟨i, hbi⟩ := hex
  have hi : i < pts.length := by by_contra hge; have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega : 0 < 2) (show pts.length ≤ i by omega))); simp [this] at hbi
  intro he; have : pts.getD i (0, 0) ∈ subsetPts pts k := List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, by simp [hbi]⟩
  rw [he] at this; simp at this

lemma subsetPts_mem_pts {pts : List (ℝ × ℝ)} {k : Nat} {p : ℝ × ℝ} (hp : p ∈ subsetPts pts k) : p ∈ pts := by
  unfold subsetPts at hp; rw [List.mem_filterMap] at hp
  rcases hp with ⟨i, hi, hopt⟩; split_ifs at hopt
  · cases hopt; rw [list_getD_eq_getElem _ _ (List.mem_range.mp hi)]; exact List.getElem_mem _

def evalMonoWNZ (p n m : Nat) : Int :=
  ∑ s ∈ Finset.range (2 ^ 12 - 1), if ((s + 1) &&& m) == (s + 1) then (laneGet p (s + 1) : Int) - (laneGet n (s + 1) : Int) else 0

lemma evalMonoW_eq_zero_add_nz (p n m : Nat) :
    evalMonoW p n m = ((laneGet p 0 : Int) - (laneGet n 0 : Int)) + evalMonoWNZ p n m := by
  unfold evalMonoW evalMonoWNZ
  change (∑ s ∈ Finset.range (4095 + 1), if (s &&& m) == s then (laneGet p s : Int) - (laneGet n s : Int) else 0) =
    ((laneGet p 0 : Int) - (laneGet n 0 : Int)) + ∑ s ∈ Finset.range 4095, if ((s + 1) &&& m) == (s + 1) then (laneGet p (s + 1) : Int) - (laneGet n (s + 1) : Int) else 0
  rw [Finset.sum_range_succ']; simp only [Nat.zero_and, beq_self_eq_true, ↓reduceIte]; exact add_comm _ _

lemma evalMonoW_swap (p n m : Nat) : evalMonoW n p m = -evalMonoW p n m := by
  unfold evalMonoW; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> omega

lemma evalMonoWNZ_swap (p n m : Nat) : evalMonoWNZ n p m = -evalMonoWNZ p n m := by
  unfold evalMonoWNZ; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> omega

def monoItemsNZ (pts : List (ℝ × ℝ)) (p n : Nat) : List (ℝ × List (ℝ × ℝ)) :=
  (List.range (2 ^ pts.length - 1)).map fun s =>
    (((laneGet p (s + 1) : Int) - (laneGet n (s + 1) : Int) : ℝ), subsetPts pts (s + 1))

lemma monoItemsNZ_ok {pts : List (ℝ × ℝ)} (hbd : ∀ q ∈ pts, sqDist2 q (0, 0) ≤ 25) (p n : Nat) :
    PatItemsOk (monoItemsNZ pts p n) := by
  intro it hit; unfold monoItemsNZ at hit; rcases List.mem_map.mp hit with ⟨s, hs, rfl⟩
  rw [List.mem_range] at hs
  refine ⟨subsetPts_ne_nil (by have := Nat.two_pow_pos pts.length; omega) (by omega), fun q hq => hbd q (subsetPts_mem_pts hq)⟩

lemma evalMonoWNZ_eq_patItems (S' : Set (ℝ × ℝ)) (pts : List (ℝ × ℝ)) {p n : Nat}
    (hlen : pts.length ≤ 12) (hp : p < 2 ^ (64 * 2 ^ pts.length)) (hn : n < 2 ^ (64 * 2 ^ pts.length))
    (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    (evalMonoWNZ p n (maskOfPts S' pts t θ refl) : ℝ) = evalPatItems S' (monoItemsNZ pts p n) t θ refl := by
  unfold evalMonoWNZ evalPatItems monoItemsNZ
  have hle : 2 ^ pts.length - 1 ≤ 2 ^ 12 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hlen) 1
  have hsub : (∑ s ∈ Finset.range (2 ^ 12 - 1), if ((s + 1) &&& maskOfPts S' pts t θ refl) == s + 1 then (laneGet p (s + 1) : Int) - (laneGet n (s + 1) : Int) else 0) =
      ∑ s ∈ Finset.range (2 ^ pts.length - 1), if ((s + 1) &&& maskOfPts S' pts t θ refl) == s + 1 then (laneGet p (s + 1) : Int) - (laneGet n (s + 1) : Int) else 0 := by
    refine (Finset.sum_subset (Finset.range_mono hle) fun s _ hns => ?_).symm
    rw [Finset.mem_range] at hns
    have hge : 2 ^ pts.length ≤ s + 1 := by have := Nat.two_pow_pos pts.length; omega
    rw [laneGet_zero_of_lt_pow hp hge, laneGet_zero_of_lt_pow hn hge]; simp
  rw [hsub, Int.cast_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range, Function.comp_apply]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsl : s + 1 < 2 ^ pts.length := by have := Finset.mem_range.mp hs; have := Nat.two_pow_pos pts.length; omega
  unfold patInd
  by_cases h : ((s + 1) &&& maskOfPts S' pts t θ refl) == s + 1
  · rw [ite_eq_left h, ite_eq_left ((sub_maskOfPts_iff S' pts t θ refl hsl).mp h), Int.cast_sub, Int.cast_natCast, mul_one]
  · have hnt : ¬ ∀ q ∈ subsetPts pts (s + 1), rigid2 t θ refl q ∈ S' := fun hc => h ((sub_maskOfPts_iff S' pts t θ refl hsl).mpr hc)
    rw [ite_eq_right h, ite_eq_right hnt, Int.cast_zero, mul_zero]

lemma e2Avg_monoItemsNZ_cong (S' : Set (ℝ × ℝ)) {u v : List (ℝ × ℝ)}
    (hlen : u.length = v.length) {t₀ : ℝ × ℝ} {θ₀ : ℝ} {r₀ : Bool}
    (hmap : ∀ i < u.length, rigid2 t₀ θ₀ r₀ (u.getD i (0, 0)) = v.getD i (0, 0)) (p n : Nat) :
    ((monoItemsNZ u p n).map fun it => it.1 * e2Avg (patInd S' it.2)).sum =
    ((monoItemsNZ v p n).map fun it => it.1 * e2Avg (patInd S' it.2)).sum := by
  unfold monoItemsNZ; rw [hlen]; simp only [List.map_map]
  apply congrArg List.sum; refine List.map_congr_left fun s _ => ?_
  exact congrArg (fun z => (((laneGet p (s + 1) : Int) - (laneGet n (s + 1) : Int) : ℝ)) * z)
    (e2Avg_patInd_eq_of_rigid2 S' (ps := subsetPts u (s + 1)) (qs := subsetPts v (s + 1)) (t₀ := t₀) (θ₀ := θ₀) (r₀ := r₀) fun q => by
      unfold subsetPts; simp only [List.mem_filterMap, List.mem_range]; constructor
      · rintro ⟨i, hi, hopt⟩; split_ifs at hopt with hbi
        cases hopt; exact ⟨u.getD i (0, 0), ⟨i, by omega, by simp [hbi]⟩, hmap i (by omega)⟩
      · rintro ⟨p', ⟨i, hi, hopt⟩, rfl⟩; split_ifs at hopt with hbi
        cases hopt; exact ⟨i, by omega, by simp only [hbi, ↓reduceIte, Option.some.injEq]; exact (hmap i hi).symm⟩).symm

/-! ## 3. `addLanePN` Carry-Free Semantics -/

def pnBounded (B : Nat) (pn : Nat × Nat) : Prop :=
  pn.1 < 2 ^ (64 * 2 ^ 12) ∧ pn.2 < 2 ^ (64 * 2 ^ 12) ∧
  ∀ i < 2 ^ 12, laneGet pn.1 i < B ∧ laneGet pn.2 i < B

lemma pnBounded_zero (B : Nat) (hB : 0 < B) : pnBounded B (0, 0) :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, fun _ _ => ⟨by simpa [laneGet] using hB, by simpa [laneGet] using hB⟩⟩

lemma addLanePN_spec {B D : Nat} {pn : Nat × Nat} {idx : Nat} {dv : Int}
    (hpn : pnBounded B pn) (hidx : idx < 2 ^ 12) (hdv : dv.natAbs < D) (hsum : B + D ≤ 2 ^ 64) :
    pnBounded (B + D) (addLanePN pn idx dv) ∧
    ∀ i < 2 ^ 12, (laneGet (addLanePN pn idx dv).1 i : Int) - (laneGet (addLanePN pn idx dv).2 i : Int) =
      ((laneGet pn.1 i : Int) - (laneGet pn.2 i : Int)) + if i = idx then dv else 0 := by
  have hsh_lt : ∀ v < 2 ^ 64, (v <<< (64 * idx)) < 2 ^ (64 * 2 ^ 12) ∧
      ∀ i < 2 ^ 12, laneGet (v <<< (64 * idx)) i = if i = idx then v else 0 := fun v hv => by
    have hlt : v <<< (64 * idx) < 2 ^ (64 * 2 ^ 12) := by
      apply lt_two_pow_of_testBit; intro k hk
      rw [Nat.testBit_shiftLeft]
      by_cases hge : 64 * idx ≤ k
      · simp only [hge, decide_true, Bool.true_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
      · simp [hge]
    refine ⟨hlt, fun i hi => ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hkl : k < 64
    · rw [testBit_laneGet_eq _ i k hkl, Nat.testBit_shiftLeft]
      by_cases hii : i = idx
      · subst hii; simp [show 64 * i ≤ 64 * i + k by omega]
      · simp only [hii, ↓reduceIte, Nat.zero_testBit]
        by_cases hge : 64 * idx ≤ 64 * i + k
        · simp only [hge, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
        · simp [hge]
    · split_ifs <;> simp [laneGet, laneMod, Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 64)) (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ k))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega : 64 ≤ k)))]
  unfold addLanePN
  by_cases hnn : 0 ≤ dv
  · simp only [hnn, ↓reduceIte]
    have hv : dv.toNat < D := by omega
    obtain ⟨hsl, hsg⟩ := hsh_lt dv.toNat (by omega)
    have ha := laneGet_add_no_carry (2 ^ 12) pn.1 (dv.toNat <<< (64 * idx)) hpn.1 hsl (fun i hi => by rw [hsg i hi]; have := (hpn.2.2 i hi).1; split_ifs <;> omega)
    refine ⟨⟨ha.1, hpn.2.1, fun i hi => ⟨by dsimp only; rw [ha.2 i hi, hsg i hi]; have h1 := (hpn.2.2 i hi).1; split_ifs <;> (clear * - h1 hv; omega), Nat.lt_of_lt_of_le (hpn.2.2 i hi).2 (Nat.le_add_right _ _)⟩⟩, fun i hi => ?_⟩
    rw [ha.2 i hi, hsg i hi]; split_ifs <;> (clear * - hnn; omega)
  · simp only [hnn, ↓reduceIte]
    have hv : (-dv).toNat < D := by omega
    obtain ⟨hsl, hsg⟩ := hsh_lt (-dv).toNat (by omega)
    have ha := laneGet_add_no_carry (2 ^ 12) pn.2 ((-dv).toNat <<< (64 * idx)) hpn.2.1 hsl (fun i hi => by rw [hsg i hi]; have := (hpn.2.2 i hi).2; split_ifs <;> omega)
    refine ⟨⟨hpn.1, ha.1, fun i hi => ⟨Nat.lt_of_lt_of_le (hpn.2.2 i hi).1 (Nat.le_add_right _ _), by dsimp only; rw [ha.2 i hi, hsg i hi]; have h2 := (hpn.2.2 i hi).2; split_ifs <;> (clear * - h2 hv; omega)⟩⟩, fun i hi => ?_⟩
    rw [ha.2 i hi, hsg i hi]; split_ifs <;> (clear * - hnn; omega)

/-! ## 4. `pqIdxAux` Soundness & `probePts` Helpers -/

lemma pqIdxAux_eq : ∀ (xs : List (Int × Int)) (off : Nat) (p q : Int) (k : Nat),
    pqIdxAux xs off p q = Int.ofNat k →
    off ≤ k ∧ k < off + xs.length ∧ xs.getD (k - off) (0, 0) = (p, q)
  | [], _, _, _, _, h => by simp [pqIdxAux] at h
  | (a, b) :: r, off, p, q, k, h => by
      simp only [pqIdxAux] at h
      split_ifs at h with hab
      · cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        exact ⟨le_rfl, by simp, by simp [hab.1, hab.2]⟩
      · obtain ⟨h1, h2, h3⟩ := pqIdxAux_eq r (off + 1) p q k h
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [show k - off = (k - (off + 1)) + 1 by omega, List.getD_cons_succ]; exact h3

noncomputable def probePts (p : Nat) : List (ℝ × ℝ) := (probeCoords p).map ptV2

theorem probePts_sqDist_le_25 (p : Nat) (hp : p < 3) (q : ℝ × ℝ) (hq : q ∈ probePts p) :
    sqDist2 q (0, 0) ≤ 25 := by
  have hchk : (List.range 3).all (fun pi =>
      (probeCoords pi).all fun c => let pq := dist2V2Pure c (0,0,0,0); decide (pq.1 + 6 * |pq.2| ≤ 32400)) = true := by
    decide +kernel
  have hp_ok := List.all_eq_true.mp hchk p (List.mem_range.mpr hp)
  unfold probePts at hq; rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩
  have hc_ok := of_decide_eq_true (List.all_eq_true.mp hp_ok c hc)
  have h1296 := ptV2_sqDist c (0, 0, 0, 0)
  have h0 : ptV2 (0, 0, 0, 0) = (0, 0) := by unfold ptV2; simp
  rw [h0] at h1296
  have hs33 : Real.sqrt 33 ≤ 6 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set pq := dist2V2 c (0, 0, 0, 0)
  have hq_le : (pq.2 : ℝ) * Real.sqrt 33 ≤ 6 * |(pq.2 : ℝ)| :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
      (by linarith [mul_le_mul_of_nonneg_left hs33 (abs_nonneg (pq.2 : ℝ))])
  have hcast : (pq.1 : ℝ) + 6 * |(pq.2 : ℝ)| ≤ 32400 := by
    have : ((pq.1 + 6 * |pq.2| : Int) : ℝ) ≤ 32400 := by exact_mod_cast hc_ok
    simpa [Int.cast_abs] using this
  linarith

theorem probe_sym_isom (p : Nat) (hp : p < 3) :
    ∃ (t₀ : ℝ × ℝ) (θ₀ : ℝ) (r₀ : Bool),
      ∀ i < (probeCoords p).length,
        rigid2 t₀ θ₀ r₀ (ptV2 ((probeCoords p).getD i (0,0,0,0))) =
        ptV2 ((probeCoords p).getD (applySym (probeNC p) (probeNL p) (probeSymC p) i) (0,0,0,0)) := by
  have hchk : (List.range 3).all (fun pi =>
      let cs := probeCoords pi; let sym := applySym (probeNC pi) (probeNL pi) (probeSymC pi)
      checkPairListCong cs ((List.range cs.length).map fun i => cs.getD (sym i) (0,0,0,0))) = true := by
    decide +kernel
  obtain ⟨_, t₀, θ₀, r₀, hm⟩ := exists_rigid2_of_checkPairListCong (List.all_eq_true.mp hchk p (List.mem_range.mpr hp))
  exact ⟨t₀, θ₀, r₀, fun i hi => by have := hm i hi; simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] using this⟩

/-! ## 5. Probe Masks (`mcOf`, `mlOf`, `mrOf`) & `sym` Identity -/

noncomputable def mcPts (p : Nat) : List (ℝ × ℝ) :=
  (List.range (probeNC p)).map fun i => ptV2 ((probeCoords p).getD i (0,0,0,0))

noncomputable def mlPts (p : Nat) : List (ℝ × ℝ) :=
  (probeLOrder p).map fun j => ptV2 ((probeCoords p).getD (probeNC p + j) (0,0,0,0))

noncomputable def mrPts (p : Nat) : List (ℝ × ℝ) :=
  (probeLOrder p).map fun j => ptV2 ((probeCoords p).getD (probeNC p + probeNL p + j) (0,0,0,0))

noncomputable def mcOf (S' : Set (ℝ × ℝ)) (p : Nat) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) : Nat :=
  maskOfPts S' (mcPts p) t θ refl

noncomputable def mlOf (S' : Set (ℝ × ℝ)) (p : Nat) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) : Nat :=
  maskOfPts S' (mlPts p) t θ refl

noncomputable def mrOf (S' : Set (ℝ × ℝ)) (p : Nat) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) : Nat :=
  maskOfPts S' (mrPts p) t θ refl

lemma testBit_symMcOf {symC : List Nat} {nC mc : Nat}
    (hlen : symC.length = nC) (hinv : ∀ i < nC, symC.getD i 0 < nC ∧ symC.getD (symC.getD i 0) 0 = i)
    (_hmc : mc < 2 ^ nC) (k : Nat) :
    Nat.testBit (symMcOf symC mc) k = if k < nC then Nat.testBit mc (symC.getD k 0) else false := by
  have haux : ∀ (s : List Nat) (off m acc : Nat),
      (∀ i < s.length, s.getD i 0 = symC.getD (off + i) 0) → off + s.length ≤ nC →
      Nat.testBit (mapBitPerm s m acc) k =
        (Nat.testBit acc k || decide (∃ i < s.length, symC.getD (off + i) 0 = k ∧ Nat.testBit m i = true)) := by
    intro s; induction s with
    | nil => intro _ _ _ _ _; simp [mapBitPerm]
    | cons a r ih =>
        intro off m acc hs hle
        simp only [mapBitPerm]
        have ha : a = symC.getD off 0 := by simpa using hs 0 (by simp)
        rw [ih (off + 1) (m >>> 1) _ (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hs (i + 1) (by simp; omega)) (by simp at hle; omega)]
        by_cases hm0 : (m &&& 1) == 1
        · have hmb : Nat.testBit m 0 = true := by rw [Nat.testBit_zero]; have := beq_iff_eq.mp hm0; rw [Nat.and_one_is_mod] at this; simp [this]
          simp only [hm0, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.or_assoc, ha]
          congr 1; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq, List.length_cons]
          constructor
          · rintro (rfl | ⟨i, hi, heq, hbi⟩)
            · exact ⟨0, by omega, by simp, hmb⟩
            · exact ⟨i + 1, by omega, by rwa [show off + (i + 1) = off + 1 + i by omega], by simpa [Nat.testBit_shiftRight, Nat.add_comm] using hbi⟩
          · rintro ⟨i, hi, heq, hbi⟩; cases i with
            | zero => left; simpa using heq
            | succ i' => right; exact ⟨i', by omega, by rwa [show off + 1 + i' = off + (i' + 1) by omega], by simpa [Nat.testBit_shiftRight, Nat.add_comm] using hbi⟩
        · have hmb : Nat.testBit m 0 = false := by rw [Nat.testBit_zero]; have : m &&& 1 ≠ 1 := fun hc => hm0 (beq_iff_eq.mpr hc); rw [Nat.and_one_is_mod] at this; simp [show m % 2 = 0 by omega]
          simp only [hm0, Bool.false_eq_true, ↓reduceIte]
          congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, List.length_cons]
          constructor
          · rintro ⟨i, hi, heq, hbi⟩; exact ⟨i + 1, by omega, by rwa [show off + (i + 1) = off + 1 + i by omega], by simpa [Nat.testBit_shiftRight, Nat.add_comm] using hbi⟩
          · rintro ⟨i, hi, heq, hbi⟩; cases i with
            | zero => simp [hmb] at hbi
            | succ i' => exact ⟨i', by omega, by rwa [show off + 1 + i' = off + (i' + 1) by omega], by simpa [Nat.testBit_shiftRight, Nat.add_comm] using hbi⟩
  unfold symMcOf; rw [haux symC 0 mc 0 (fun i _ => by simp) (by omega), Nat.zero_testBit, Bool.false_or, hlen]
  by_cases hk : k < nC
  · rw [ite_eq_left hk]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Nat.zero_add]
    constructor
    · rintro ⟨i, hi, heq, hbi⟩; rw [← heq, (hinv i hi).2]; exact hbi
    · intro hbi; exact ⟨symC.getD k 0, (hinv k hk).1, (hinv k hk).2, hbi⟩
  · rw [ite_eq_right hk, decide_eq_false_iff_not]; rintro ⟨i, hi, heq, _⟩; rw [Nat.zero_add] at heq; have := (hinv i hi).1; omega

lemma probe_findIdx_lOrd {p : Nat} (hp : p < 3) {j : Nat} (hj : j < probeNL p) :
    findIdx (probeLOrder p) j < probeNL p ∧ (probeLOrder p).getD (findIdx (probeLOrder p) j) 0 = j := by
  obtain ⟨_, hllen, _, hlOrd⟩ := probe_sym_lOrd_ok p hp
  have hmem : j ∈ probeLOrder p := List.elem_iff.mp (hlOrd j hj).2
  have haux : ∀ (ys : List Nat) (idx : Nat), j ∈ ys →
      idx ≤ findIdxAux ys j idx ∧ findIdxAux ys j idx < idx + ys.length ∧ ys.getD (findIdxAux ys j idx - idx) 0 = j := by
    intro ys; induction ys with
    | nil => intro _ h; simp at h
    | cons x r ih =>
        intro idx h; simp only [findIdxAux]; split_ifs with hxj
        · exact ⟨le_rfl, by simp, by simp [beq_iff_eq.mp hxj]⟩
        · rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl (fun hc => hxj (beq_iff_eq.mpr hc))
          · obtain ⟨h1, h2, h3⟩ := ih (idx + 1) hr
            refine ⟨by omega, by simp; omega, ?_⟩
            rw [show findIdxAux r j (idx + 1) - idx = (findIdxAux r j (idx + 1) - (idx + 1)) + 1 by omega, List.getD_cons_succ]; exact h3
  obtain ⟨_, h2, h3⟩ := haux (probeLOrder p) 0 hmem
  exact ⟨by unfold findIdx; omega, by unfold findIdx; simpa using h3⟩

lemma testBit_compressBits_CL (S' : Set (ℝ × ℝ)) {p : Nat} (hp : p < 3) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool)
    (useR : Bool) (tup : List Nat) (htup : ∀ v ∈ tup, v < probeNC p + probeNL p) :
    let nC := probeNC p; let nL := probeNL p; let lOrd := probeLOrder p
    let sym := applySym nC nL (probeSymC p)
    let tgt := tup.map (fun v => if v < nC then v + nL else findIdx lOrd (v - nC))
    let mCL := if useR then (symMcOf (probeSymC p) (mcOf S' p t θ refl) <<< nL) ||| mrOf S' p t θ refl
               else (mcOf S' p t θ refl <<< nL) ||| mlOf S' p t θ refl
    compressBits tgt mCL = maskOfPts S' (tup.map fun v => ptV2 ((probeCoords p).getD (if useR then sym v else v) (0,0,0,0))) t θ refl := by
  obtain ⟨hclen, hllen, hsym, hlOrd⟩ := probe_sym_lOrd_ok p hp
  have hsym_len : (probeSymC p).length = probeNC p := by
    have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hmc_lt : mcOf S' p t θ refl < 2 ^ probeNC p := by simpa [mcOf, mcPts] using maskOfPts_lt S' (mcPts p) t θ refl
  have hml_lt : mlOf S' p t θ refl < 2 ^ probeNL p := by simpa [mlOf, mlPts, hllen] using maskOfPts_lt S' (mlPts p) t θ refl
  have hmr_lt : mrOf S' p t θ refl < 2 ^ probeNL p := by simpa [mrOf, mrPts, hllen] using maskOfPts_lt S' (mrPts p) t θ refl
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_compressBits, testBit_maskOfPts]; simp only [List.length_map]
  by_cases hk : k < tup.length
  · rw [ite_eq_left hk, ite_eq_left hk]
    rw [list_getD_eq_getElem _ _ (by simp; exact hk), list_getD_eq_getElem _ _ (by simp; exact hk), List.getElem_map, List.getElem_map]
    set v := tup[k]
    have hv : v < probeNC p + probeNL p := htup v (List.getElem_mem hk)
    cases useR
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hvc : v < probeNC p
      · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hml_lt (Nat.pow_le_pow_right (by omega) (by omega : probeNL p ≤ v + probeNL p)))
        rw [ite_eq_left hvc]; simp only [show probeNL p ≤ v + probeNL p by omega, decide_true, Bool.true_and, Nat.add_sub_cancel, h0, Bool.or_false]
        rw [mcOf, testBit_maskOfPts, show (mcPts p).length = probeNC p by simp [mcPts], ite_eq_left hvc]
        simp [mcPts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hvc]
      · obtain ⟨hfl, hfg⟩ := probe_findIdx_lOrd hp (j := v - probeNC p) (by omega)
        rw [ite_eq_right hvc]; simp only [show ¬ probeNL p ≤ findIdx (probeLOrder p) (v - probeNC p) by omega, decide_false, Bool.false_and, Bool.false_or]
        rw [mlOf, testBit_maskOfPts, show (mlPts p).length = probeNL p by simp [mlPts, hllen], ite_eq_left hfl]
        have hgl : (mlPts p).getD (findIdx (probeLOrder p) (v - probeNC p)) (0, 0) = ptV2 ((probeCoords p).getD v (0, 0, 0, 0)) := by
          rw [list_getD_eq_getElem _ _ (by simp [mlPts, hllen]; exact hfl)]
          simp only [mlPts, List.getElem_map]
          rw [← list_getD_eq_getElem (probeLOrder p) 0 (hllen.symm ▸ hfl), hfg, show probeNC p + (v - probeNC p) = v by omega]
        rw [hgl]
    · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hvc : v < probeNC p
      · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hmr_lt (Nat.pow_le_pow_right (by omega) (by omega : probeNL p ≤ v + probeNL p)))
        rw [ite_eq_left hvc]; simp only [show probeNL p ≤ v + probeNL p by omega, decide_true, Bool.true_and, Nat.add_sub_cancel, h0, Bool.or_false]
        rw [testBit_symMcOf hsym_len hsym hmc_lt v, ite_eq_left hvc, mcOf, testBit_maskOfPts,
          show (mcPts p).length = probeNC p by simp [mcPts], ite_eq_left (hsym v hvc).1]
        have hgm : (mcPts p).getD ((probeSymC p).getD v 0) (0, 0) = ptV2 ((probeCoords p).getD ((probeSymC p).getD v 0) (0, 0, 0, 0)) := by
          rw [list_getD_eq_getElem _ _ (by simp [mcPts]; exact (hsym v hvc).1)]
          simp only [mcPts, List.getElem_map, List.getElem_range]
        rw [hgm]; simp only [applySym, hvc, ↓reduceIte]
      · obtain ⟨hfl, hfg⟩ := probe_findIdx_lOrd hp (j := v - probeNC p) (by omega)
        rw [ite_eq_right hvc]; simp only [show ¬ probeNL p ≤ findIdx (probeLOrder p) (v - probeNC p) by omega, decide_false, Bool.false_and, Bool.false_or]
        rw [mrOf, testBit_maskOfPts, show (mrPts p).length = probeNL p by simp [mrPts, hllen], ite_eq_left hfl]
        have hgr : (mrPts p).getD (findIdx (probeLOrder p) (v - probeNC p)) (0, 0) = ptV2 ((probeCoords p).getD (v + probeNL p) (0, 0, 0, 0)) := by
          rw [list_getD_eq_getElem _ _ (by simp [mrPts, hllen]; exact hfl)]
          simp only [mrPts, List.getElem_map]
          rw [← list_getD_eq_getElem (probeLOrder p) 0 (hllen.symm ▸ hfl), hfg, show probeNC p + probeNL p + (v - probeNC p) = v + probeNL p by omega]
        rw [hgr]; simp only [applySym, hvc, hv, ↓reduceIte]
  · simp [hk]

end C100a
