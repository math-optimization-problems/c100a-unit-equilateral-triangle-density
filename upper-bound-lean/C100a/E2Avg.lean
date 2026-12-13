module

public import C100a.BochnerL2
public import C100a.CombCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

open MeasureTheory Real Set Finset
open scoped Classical

noncomputable def moserVert (i : Nat) : ℝ × ℝ :=
  moserPt (coordsMoser.getD i (0, 0, 0, 0))

def disk2 (x₀ : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {y : ℝ × ℝ | sqDist2 y x₀ < R ^ 2}

noncomputable def ind2 (S' : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  S'.indicator (fun _ => (1 : ℝ))

noncomputable def patInd (S' : Set (ℝ × ℝ)) (ps : List (ℝ × ℝ)) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) : ℝ :=
  if ∀ p ∈ ps, rigid2 t θ refl p ∈ S' then 1 else 0

noncomputable def e2Avg (F : (ℝ × ℝ) → ℝ → Bool → ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * (
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, F t θ false) +
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, F t θ true))

lemma moserVert_sqDist_le_25 (i : Nat) (hi : i < 19) :
    sqDist2 (moserVert i) (0, 0) ≤ 25 := by
  have h12 : 12 * sqDist2 (moserVert i) (0, 0) =
      ((pqSqDist (coordsMoser.getD i (0, 0, 0, 0)) (0, 0, 0, 0)).1 : ℝ) +
      ((pqSqDist (coordsMoser.getD i (0, 0, 0, 0)) (0, 0, 0, 0)).2 : ℝ) * Real.sqrt 33 := by
    have h0 : moserPt (0, 0, 0, 0) = (0, 0) := by unfold moserPt; simp
    rw [← h0]; exact moserPt_sqDist _ _
  have hchk : (List.range 19).all (fun j =>
      let pq := pqSqDist (coordsMoser.getD j (0, 0, 0, 0)) (0, 0, 0, 0)
      decide (pq.1 + 6 * |pq.2| ≤ 300)) = true := by rfl
  have hj := of_decide_eq_true ((List.all_eq_true.mp hchk) i (List.mem_range.mpr hi))
  have hs33 : Real.sqrt 33 ≤ 6 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs33_nn : 0 ≤ Real.sqrt 33 := Real.sqrt_nonneg _
  set pq := pqSqDist (coordsMoser.getD i (0, 0, 0, 0)) (0, 0, 0, 0)
  have hq : (pq.2 : ℝ) * Real.sqrt 33 ≤ 6 * |(pq.2 : ℝ)| := by
    calc (pq.2 : ℝ) * Real.sqrt 33 ≤ |(pq.2 : ℝ)| * Real.sqrt 33 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hs33_nn
      _ ≤ |(pq.2 : ℝ)| * 6 := mul_le_mul_of_nonneg_left hs33 (abs_nonneg _)
      _ = 6 * |(pq.2 : ℝ)| := by ring
  have hcast : (pq.1 : ℝ) + 6 * |(pq.2 : ℝ)| ≤ 300 := by
    have : ((pq.1 + 6 * |pq.2| : Int) : ℝ) ≤ 300 := by exact_mod_cast hj
    simpa [Int.cast_abs] using this
  linarith

lemma sqDist2_of_add_lt {t q x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (htq : sqDist2 (t.1 + q.1, t.2 + q.2) x₀ < R ^ 2) (hq : sqDist2 q (0, 0) ≤ 25) :
    sqDist2 t x₀ < (R + 5) ^ 2 := by
  set a := t.1 + q.1 - x₀.1
  set b := t.2 + q.2 - x₀.2
  have hab : a ^ 2 + b ^ 2 < R ^ 2 := by unfold sqDist2 at htq; simpa [a, b] using htq
  have hq' : q.1 ^ 2 + q.2 ^ 2 ≤ 25 := by unfold sqDist2 at hq; simpa using hq
  have hcs : (-a * q.1 - b * q.2) ^ 2 ≤ (a ^ 2 + b ^ 2) * (q.1 ^ 2 + q.2 ^ 2) := by
    nlinarith [sq_nonneg (a * q.2 - b * q.1)]
  have hprod : (a ^ 2 + b ^ 2) * (q.1 ^ 2 + q.2 ^ 2) ≤ (5 * R) ^ 2 := by
    have : (a ^ 2 + b ^ 2) * (q.1 ^ 2 + q.2 ^ 2) ≤ R ^ 2 * 25 :=
      mul_le_mul hab.le hq' (by positivity) (by positivity)
    linarith
  have hlin : -a * q.1 - b * q.2 ≤ 5 * R := by
    nlinarith [sq_nonneg ((-a * q.1 - b * q.2) - 5 * R)]
  unfold sqDist2
  have hexp : (t.1 - x₀.1) ^ 2 + (t.2 - x₀.2) ^ 2 = (a - q.1) ^ 2 + (b - q.2) ^ 2 := by
    dsimp only [a, b]; ring
  rw [hexp]; nlinarith

lemma sqDist2_ortho2 (θ : ℝ) (refl : Bool) (p : ℝ × ℝ) :
    sqDist2 (ortho2 θ refl p) (0, 0) = sqDist2 p (0, 0) := by
  have h := sqDist2_rigid2 (0, 0) θ refl p (0, 0)
  have h0 : rigid2 (0, 0) θ refl (0, 0) = (0, 0) := by cases refl <;> simp [rigid2, ortho2]
  have hp : rigid2 (0, 0) θ refl p = ortho2 θ refl p := by simp [rigid2]
  rwa [h0, hp] at h

lemma measurableSet_disk2 (x₀ : ℝ × ℝ) (R : ℝ) : MeasurableSet (disk2 x₀ R) :=
  isOpen_lt (by unfold sqDist2; fun_prop) continuous_const |>.measurableSet

lemma volume_disk2_lt_top (x₀ : ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) : volume (disk2 x₀ R) < ⊤ := by
  have hsub : disk2 x₀ R ⊆ Icc (x₀.1 - R) (x₀.1 + R) ×ˢ Icc (x₀.2 - R) (x₀.2 + R) := by
    intro y hy
    unfold disk2 sqDist2 at hy
    simp only [mem_ofPred_eq] at hy
    have hx : (y.1 - x₀.1) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (y.2 - x₀.2)]
    have hy' : (y.2 - x₀.2) ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (y.1 - x₀.1)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (y.1 - x₀.1 - R), sq_nonneg (y.1 - x₀.1 + R),
      sq_nonneg (y.2 - x₀.2 - R), sq_nonneg (y.2 - x₀.2 + R)]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top

lemma integrable_patInd {S' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hSm : MeasurableSet S') (hSsub : S' ⊆ disk2 x₀ R)
    {ps : List (ℝ × ℝ)} (hne : ps ≠ []) (hbd : ∀ p ∈ ps, sqDist2 p (0, 0) ≤ 25)
    (θ : ℝ) (refl : Bool) :
    Integrable (fun t : ℝ × ℝ => patInd S' ps t θ refl) volume := by
  have hmeas_set : MeasurableSet {t : ℝ × ℝ | ∀ p ∈ ps, rigid2 t θ refl p ∈ S'} := by
    clear hne hbd
    induction ps with
    | nil => simp
    | cons p r ih =>
        have heq : {t : ℝ × ℝ | ∀ q ∈ p :: r, rigid2 t θ refl q ∈ S'} =
            ((fun t : ℝ × ℝ => rigid2 t θ refl p) ⁻¹' S') ∩ {t : ℝ × ℝ | ∀ q ∈ r, rigid2 t θ refl q ∈ S'} := by
          ext t; simp
        rw [heq]
        exact (hSm.preimage (by unfold rigid2; fun_prop)).inter ih
  have hfn_eq : (fun t : ℝ × ℝ => patInd S' ps t θ refl) =
      ({t : ℝ × ℝ | ∀ p ∈ ps, rigid2 t θ refl p ∈ S'}).indicator (fun _ => (1 : ℝ)) := by
    ext t; unfold patInd Set.indicator; simp
  rw [hfn_eq]
  refine (integrable_indicator_iff hmeas_set).mpr ?_
  have hsub : {t : ℝ × ℝ | ∀ p ∈ ps, rigid2 t θ refl p ∈ S'} ⊆ disk2 x₀ (R + 5) := by
    intro t ht
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hne
    have hmem : rigid2 t θ refl p ∈ disk2 x₀ R := hSsub (ht p hp)
    have hq : sqDist2 (ortho2 θ refl p) (0, 0) ≤ 25 := by rw [sqDist2_ortho2]; exact hbd p hp
    exact sqDist2_of_add_lt hR hmem hq
  exact integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hsub) (volume_disk2_lt_top x₀ (by linarith))).ne)

lemma periodic_patInd_int (S' : Set (ℝ × ℝ)) (ps : List (ℝ × ℝ)) (refl : Bool) :
    Function.Periodic (fun θ : ℝ => ∫ t : ℝ × ℝ, patInd S' ps t θ refl) (2 * Real.pi) := by
  intro θ
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  unfold patInd
  have heq : ∀ p : ℝ × ℝ, rigid2 t (θ + 2 * Real.pi) refl p = rigid2 t θ refl p := fun p => by
    unfold rigid2 ortho2
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp [heq]

lemma e2Avg_patInd_eq_of_rigid2 (S' : Set (ℝ × ℝ)) {ps qs : List (ℝ × ℝ)}
    {t₀ : ℝ × ℝ} {θ₀ : ℝ} {r₀ : Bool}
    (hmap : ∀ q, q ∈ qs ↔ ∃ p ∈ ps, rigid2 t₀ θ₀ r₀ p = q) :
    e2Avg (patInd S' qs) = e2Avg (patInd S' ps) := by
  have hpt : ∀ (t : ℝ × ℝ) (θ : ℝ) (refl : Bool),
      patInd S' qs t θ refl =
        let s := ortho2 θ refl t₀
        patInd S' ps (t.1 + s.1, t.2 + s.2) (if refl then θ - θ₀ else θ + θ₀) (xor refl r₀) := by
    intro t θ refl
    unfold patInd
    have hiff : (∀ q ∈ qs, rigid2 t θ refl q ∈ S') ↔
        (∀ p ∈ ps, rigid2 (t.1 + (ortho2 θ refl t₀).1, t.2 + (ortho2 θ refl t₀).2)
          (if refl then θ - θ₀ else θ + θ₀) (xor refl r₀) p ∈ S') := by
      constructor
      · intro h p hp
        have hq : rigid2 t₀ θ₀ r₀ p ∈ qs := (hmap _).mpr ⟨p, hp, rfl⟩
        have h1 := h _ hq
        rwa [rigid2_comp] at h1
      · intro h q hq
        rcases (hmap q).mp hq with ⟨p, hp, rfl⟩
        rw [rigid2_comp]
        exact h p hp
    simp only [hiff]
  have hint_t : ∀ (θ : ℝ) (refl : Bool),
      (∫ t : ℝ × ℝ, patInd S' qs t θ refl) =
      ∫ t : ℝ × ℝ, patInd S' ps t (if refl then θ - θ₀ else θ + θ₀) (xor refl r₀) := by
    intro θ refl
    simp_rw [hpt _ θ refl]
    exact integral_shift_prod2 (fun t => patInd S' ps t (if refl then θ - θ₀ else θ + θ₀) (xor refl r₀))
      (ortho2 θ refl t₀)
  have hint_θ : ∀ (r : Bool) (φ : ℝ),
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, patInd S' ps t (θ + φ) r) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, patInd S' ps t θ r := by
    intro r φ
    rw [intervalIntegral.integral_comp_add_right (fun θ => ∫ t : ℝ × ℝ, patInd S' ps t θ r) φ]
    simpa [zero_add, add_comm (2 * Real.pi) φ] using (periodic_patInd_int S' ps r).intervalIntegral_add_eq φ 0
  have hfalse : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, patInd S' qs t θ false) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, patInd S' ps t θ r₀ := by
    simp_rw [hint_t _ false]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    exact hint_θ r₀ θ₀
  have htrue : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, patInd S' qs t θ true) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t : ℝ × ℝ, patInd S' ps t θ (!r₀) := by
    simp_rw [hint_t _ true]
    simp only [↓reduceIte, Bool.true_xor, sub_eq_add_neg]
    exact hint_θ (!r₀) (-θ₀)
  unfold e2Avg
  rw [hfalse, htrue]
  cases r₀
  · simp
  · simp; ring

lemma e2Avg_patInd_single {S' : Set (ℝ × ℝ)} (hSm : MeasurableSet S') (p : ℝ × ℝ) :
    e2Avg (patInd S' [p]) = (volume S').toReal := by
  have hint_t : ∀ (θ : ℝ) (refl : Bool),
      (∫ t : ℝ × ℝ, patInd S' [p] t θ refl) = (volume S').toReal := by
    intro θ refl
    have heq : (fun t : ℝ × ℝ => patInd S' [p] t θ refl) =
        fun t => ind2 S' (t.1 + (ortho2 θ refl p).1, t.2 + (ortho2 θ refl p).2) := by
      ext t; unfold patInd ind2 rigid2 Set.indicator; simp
    rw [heq, integral_shift_prod2 (ind2 S') (ortho2 θ refl p)]
    unfold ind2
    rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one]
    simp [Measure.real]
  unfold e2Avg
  simp_rw [hint_t, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma exists_rot_to_xAxis_e2 (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0) :
    ∃ θ : ℝ, ortho2 θ false v = (Real.sqrt (v.1 ^ 2 + v.2 ^ 2), 0) := by
  set r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hv))
  have hr2 : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
  set c := v.1 / r
  set s := -v.2 / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; field_simp [hrpos.ne']; linarith
  have hc1 : c ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> nlinarith [sq_nonneg s]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, ?_⟩
    have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1.1 hc1.2
    have hsin : Real.sin (Real.arccos c) = s := by
      rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs]
    unfold ortho2; simp only [Bool.false_eq_true, ↓reduceIte, hcos, hsin, Prod.mk.injEq]
    dsimp only [c, s]; constructor <;> field_simp [hrpos.ne'] <;> nlinarith [hr2]
  · refine ⟨-Real.arccos c, ?_⟩
    have hcos : Real.cos (-Real.arccos c) = c := by rw [Real.cos_neg, Real.cos_arccos hc1.1 hc1.2]
    have hsin : Real.sin (-Real.arccos c) = s := by
      rw [Real.sin_neg, Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith,
          Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs)]; ring
    unfold ortho2; simp only [Bool.false_eq_true, ↓reduceIte, hcos, hsin, Prod.mk.injEq]
    dsimp only [c, s]; constructor <;> field_simp [hrpos.ne'] <;> nlinarith [hr2]

lemma e2Avg_patInd_pair {S' : Set (ℝ × ℝ)} {p q : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r) (hdist : sqDist2 p q = r ^ 2) :
    e2Avg (patInd S' [p, q]) = radAutocorr2 (ind2 S') r := by
  set d : ℝ × ℝ := (q.1 - p.1, q.2 - p.2)
  have hd_sq : d.1 ^ 2 + d.2 ^ 2 = r ^ 2 := by
    unfold sqDist2 at hdist; dsimp only [d]; linarith
  have hd_ne : d.1 ^ 2 + d.2 ^ 2 ≠ 0 := by rw [hd_sq]; positivity
  obtain ⟨φ, hφ⟩ := exists_rot_to_xAxis_e2 d hd_ne
  have hsqrt : Real.sqrt (d.1 ^ 2 + d.2 ^ 2) = r := by rw [hd_sq, Real.sqrt_sq hr.le]
  rw [hsqrt] at hφ
  have hd_eq : d = ortho2 (-φ) false (r, 0) := by
    have h1 := congrArg (ortho2 (-φ) false) hφ
    rw [ortho2_comp] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, neg_add_cancel] at h1
    have h0 : ortho2 0 false d = d := by unfold ortho2; ext <;> simp
    rw [h0] at h1; exact h1
  have hint_t : ∀ (θ : ℝ) (refl : Bool),
      (∫ t : ℝ × ℝ, patInd S' [p, q] t θ refl) =
      autocorr2 (ind2 S') (ortho2 θ refl d) := by
    intro θ refl
    have heq : (fun t : ℝ × ℝ => patInd S' [p, q] t θ refl) =
        fun t => ind2 S' ((t.1 + (ortho2 θ refl p).1) + (ortho2 θ refl d).1,
                          (t.2 + (ortho2 θ refl p).2) + (ortho2 θ refl d).2) *
                 ind2 S' (t.1 + (ortho2 θ refl p).1, t.2 + (ortho2 θ refl p).2) := by
      ext t
      have hsum : ((t.1 + (ortho2 θ refl p).1) + (ortho2 θ refl d).1,
                   (t.2 + (ortho2 θ refl p).2) + (ortho2 θ refl d).2) = rigid2 t θ refl q := by
        have hsub := ortho2_sub θ refl q p
        have hd' : (q.1 - p.1, q.2 - p.2) = d := rfl
        rw [hd'] at hsub
        have hx := congrArg Prod.fst hsub; have hy := congrArg Prod.snd hsub
        ext <;> simp only [rigid2] <;> linarith
      rw [hsum]
      unfold patInd ind2 rigid2 Set.indicator
      by_cases hp' : (t.1 + (ortho2 θ refl p).1, t.2 + (ortho2 θ refl p).2) ∈ S' <;>
      by_cases hq' : (t.1 + (ortho2 θ refl q).1, t.2 + (ortho2 θ refl q).2) ∈ S' <;>
        simp [hp', hq']
    rw [heq]
    exact integral_shift_prod2 (fun y => ind2 S' (y.1 + (ortho2 θ refl d).1, y.2 + (ortho2 θ refl d).2) * ind2 S' y)
      (ortho2 θ refl p)
  have horth_f : ∀ θ : ℝ, ortho2 θ false d = (r * Real.cos (θ - φ), r * Real.sin (θ - φ)) := fun θ => by
    rw [hd_eq, ortho2_comp]; ext <;> simp [ortho2, sub_eq_add_neg] <;> ring
  have horth_t : ∀ θ : ℝ, ortho2 θ true d = (r * Real.cos (θ + φ), r * Real.sin (θ + φ)) := fun θ => by
    rw [hd_eq, ortho2_comp]; ext <;> simp [ortho2, sub_neg_eq_add] <;> ring
  have hper : Function.Periodic (fun θ : ℝ => autocorr2 (ind2 S') (r * Real.cos θ, r * Real.sin θ)) (2 * Real.pi) := by
    intro θ; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift_θ : ∀ α : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), autocorr2 (ind2 S') (r * Real.cos (θ + α), r * Real.sin (θ + α))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), autocorr2 (ind2 S') (r * Real.cos θ, r * Real.sin θ) := fun α => by
    rw [intervalIntegral.integral_comp_add_right (fun θ => autocorr2 (ind2 S') (r * Real.cos θ, r * Real.sin θ)) α]
    simpa [zero_add, add_comm (2 * Real.pi) α] using hper.intervalIntegral_add_eq α 0
  unfold e2Avg radAutocorr2
  simp_rw [hint_t, horth_f, horth_t, sub_eq_add_neg, hshift_θ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

noncomputable def maskOf (S' : Set (ℝ × ℝ)) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) : Nat :=
  ∑ i ∈ Finset.range 19, if rigid2 t θ refl (moserVert i) ∈ S' then 2 ^ i else 0

lemma maskOf_lt (S' : Set (ℝ × ℝ)) (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) :
    maskOf S' t θ refl < 524288 := by
  have hle : maskOf S' t θ refl ≤ ∑ i ∈ Finset.range 19, 2 ^ i := by
    unfold maskOf
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_refl _
    · exact Nat.zero_le _
  have hsum : ∑ i ∈ Finset.range 19, 2 ^ i = 524287 := by decide
  omega

lemma testBit_sum_pow2 (P : Nat → Prop) [DecidablePred P] :
    ∀ (n i : Nat), i < n →
      ((∑ j ∈ Finset.range n, if P j then 2 ^ j else 0) / 2 ^ i) % 2 = if P i then 1 else 0 := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      intro i hi
      rw [Finset.sum_range_succ]
      by_cases hlt : i < n
      · have hdiv : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
          have h1 : n = i + 1 + (n - i - 1) := by omega
          conv_lhs => rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
          exact Nat.mul_assoc _ _ _
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
        by_cases hp : P n
        · simp only [hp, ↓reduceIte]
          rw [hdiv, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]; exact ih i hlt
        · simp only [hp, ↓reduceIte, Nat.add_zero]; exact ih i hlt
      · have heq : i = n := by omega
        subst i
        have hsmall : (∑ j ∈ Finset.range n, if P j then 2 ^ j else 0) < 2 ^ n := by
          have h1 : (∑ j ∈ Finset.range n, if P j then 2 ^ j else 0) ≤ ∑ j ∈ Finset.range n, 2 ^ j :=
            Finset.sum_le_sum fun j _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
          have h2_all : ∀ m : Nat, ∑ j ∈ Finset.range m, 2 ^ j < 2 ^ m := fun m => by
            induction m with
            | zero => simp
            | succ k ihk => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
          have h2 := h2_all n
          omega
        have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
        by_cases hp : P n
        · simp only [hp, ↓reduceIte]
          rw [show (∑ j ∈ Finset.range n, if P j then 2 ^ j else 0) + 2 ^ n =
            (∑ j ∈ Finset.range n, if P j then 2 ^ j else 0) + 2 ^ n * 1 by omega,
            Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hsmall]
        · simp only [hp, ↓reduceIte, Nat.add_zero, Nat.div_eq_of_lt hsmall]

lemma isSubmask_iff_bits : ∀ (k m t : Nat), m < 2 ^ k → t < 2 ^ k →
    (isSubmask k m t = true ↔ ∀ i < k, (t / 2 ^ i) % 2 = 1 → (m / 2 ^ i) % 2 = 1)
  | 0, _, _, _, _ => by simp [isSubmask]
  | k + 1, m, t, hm, ht => by
      have hkpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      unfold isSubmask; dsimp only []
      by_cases hml : m < 2 ^ k
      · simp only [hml, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨htl, hsub⟩ i hi hti
          by_cases hik : i < k
          · exact (isSubmask_iff_bits k m t hml htl).mp hsub i hik hti
          · have heq : i = k := by omega
            subst i; rw [Nat.div_eq_of_lt htl] at hti; simp at hti
        · intro hall
          have htl : t < 2 ^ k := by
            by_contra hge
            have htk : (t / 2 ^ k) % 2 = 1 := by
              have hq : t / 2 ^ k = 1 :=
                Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hkpos).mpr (by omega)))
                  ((Nat.le_div_iff_mul_le hkpos).mpr (by omega))
              rw [hq]
            have hmk := hall k (by omega) htk
            rw [Nat.div_eq_of_lt hml] at hmk; simp at hmk
          exact ⟨htl, (isSubmask_iff_bits k m t hml htl).mpr (fun i hik => hall i (by omega))⟩
      · simp only [hml, ↓reduceIte]
        have hm' : m - 2 ^ k < 2 ^ k := by omega
        by_cases htl : t < 2 ^ k
        · simp only [htl, ↓reduceIte]
          rw [isSubmask_iff_bits k (m - 2 ^ k) t hm' htl]
          constructor
          · intro h i hi hti
            by_cases hik : i < k
            · have h2k : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
                have h1 : k = i + 1 + (k - i - 1) := by omega
                conv_lhs => rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
                exact Nat.mul_assoc _ _ _
              have hsub_div : m = (m - 2 ^ k) + 2 ^ i * (2 * 2 ^ (k - i - 1)) := by omega
              rw [hsub_div, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]
              exact h i hik hti
            · have heq : i = k := by omega
              subst i; rw [Nat.div_eq_of_lt htl] at hti; simp at hti
          · intro hall i hik hti
            have hmi := hall i (by omega) hti
            have h2k : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
              have h1 : k = i + 1 + (k - i - 1) := by omega
              conv_lhs => rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
              exact Nat.mul_assoc _ _ _
            have hsub_div : m = (m - 2 ^ k) + 2 ^ i * (2 * 2 ^ (k - i - 1)) := by omega
            rw [hsub_div, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left] at hmi
            exact hmi
        · simp only [htl, ↓reduceIte]
          have ht' : t - 2 ^ k < 2 ^ k := by omega
          rw [isSubmask_iff_bits k (m - 2 ^ k) (t - 2 ^ k) hm' ht']
          constructor
          · intro h i hi hti
            by_cases hik : i < k
            · have h2k : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
                have h1 : k = i + 1 + (k - i - 1) := by omega
                conv_lhs => rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
                exact Nat.mul_assoc _ _ _
              have hme : m = (m - 2 ^ k) + 2 ^ i * (2 * 2 ^ (k - i - 1)) := by omega
              have hte : t = (t - 2 ^ k) + 2 ^ i * (2 * 2 ^ (k - i - 1)) := by omega
              rw [hte, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left] at hti
              rw [hme, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]
              exact h i hik hti
            · have heq : i = k := by omega
              subst i
              have hq : m / 2 ^ k = 1 :=
                Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hkpos).mpr (by omega)))
                  ((Nat.le_div_iff_mul_le hkpos).mpr (by omega))
              rw [hq]
          · intro hall i hik hti
            have h2k : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
              have h1 : k = i + 1 + (k - i - 1) := by omega
              conv_lhs => rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
              exact Nat.mul_assoc _ _ _
            have hme : m = (m - 2 ^ k) + 2 ^ i * (2 * 2 ^ (k - i - 1)) := by omega
            have hte : t = (t - 2 ^ k) + 2 ^ i * (2 * 2 ^ (k - i - 1)) := by omega
            have hti' : (t / 2 ^ i) % 2 = 1 := by
              rw [hte, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]; exact hti
            have hmi := hall i (by omega) hti'
            rw [hme, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left] at hmi
            exact hmi

end C100a
