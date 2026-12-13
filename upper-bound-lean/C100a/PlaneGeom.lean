module

public import C100a.CombCore
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace C100a

noncomputable def moserPt (c : Int × Int × Int × Int) : ℝ × ℝ :=
  let a : ℝ := c.1
  let b : ℝ := c.2.1
  let cc : ℝ := c.2.2.1
  let d : ℝ := c.2.2.2
  ((12 * a + 6 * b + 10 * cc + 5 * d - d * Real.sqrt 33) / 12,
   ((6 * b + 5 * d) * Real.sqrt 3 + (2 * cc + d) * Real.sqrt 11) / 12)

def sqDist2 (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem moserPt_sqDist (c1 c2 : Int × Int × Int × Int) :
    12 * sqDist2 (moserPt c1) (moserPt c2) =
      ((pqSqDist c1 c2).1 : ℝ) + ((pqSqDist c1 c2).2 : ℝ) * Real.sqrt 33 := by
  unfold moserPt sqDist2 pqSqDist
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hs33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  push_cast
  have hdx : (12 * (c1.1 : ℝ) + 6 * c1.2.1 + 10 * c1.2.2.1 + 5 * c1.2.2.2 - c1.2.2.2 * Real.sqrt 33) / 12 -
      (12 * (c2.1 : ℝ) + 6 * c2.2.1 + 10 * c2.2.2.1 + 5 * c2.2.2.2 - c2.2.2.2 * Real.sqrt 33) / 12 =
      (12 * ((c1.1 : ℝ) - c2.1) + 6 * ((c1.2.1 : ℝ) - c2.2.1) + 10 * ((c1.2.2.1 : ℝ) - c2.2.2.1) +
        5 * ((c1.2.2.2 : ℝ) - c2.2.2.2) - ((c1.2.2.2 : ℝ) - c2.2.2.2) * Real.sqrt 33) / 12 := by ring
  have hdy : ((6 * (c1.2.1 : ℝ) + 5 * c1.2.2.2) * Real.sqrt 3 + (2 * c1.2.2.1 + c1.2.2.2) * Real.sqrt 11) / 12 -
      ((6 * (c2.2.1 : ℝ) + 5 * c2.2.2.2) * Real.sqrt 3 + (2 * c2.2.2.1 + c2.2.2.2) * Real.sqrt 11) / 12 =
      ((6 * ((c1.2.1 : ℝ) - c2.2.1) + 5 * ((c1.2.2.2 : ℝ) - c2.2.2.2)) * Real.sqrt 3 +
        (2 * ((c1.2.2.1 : ℝ) - c2.2.2.1) + ((c1.2.2.2 : ℝ) - c2.2.2.2)) * Real.sqrt 11) / 12 := by ring
  rw [hdx, hdy]
  set a : ℝ := (c1.1 : ℝ) - c2.1
  set b : ℝ := (c1.2.1 : ℝ) - c2.2.1
  set c : ℝ := (c1.2.2.1 : ℝ) - c2.2.2.1
  set d : ℝ := (c1.2.2.2 : ℝ) - c2.2.2.2
  have hexp : 12 * (((12 * a + 6 * b + 10 * c + 5 * d - d * Real.sqrt 33) / 12) ^ 2 +
      (((6 * b + 5 * d) * Real.sqrt 3 + (2 * c + d) * Real.sqrt 11) / 12) ^ 2) =
      ((12 * a + 6 * b + 10 * c + 5 * d) ^ 2 + d ^ 2 * Real.sqrt 33 ^ 2 -
        2 * (12 * a + 6 * b + 10 * c + 5 * d) * d * Real.sqrt 33 +
        (6 * b + 5 * d) ^ 2 * Real.sqrt 3 ^ 2 + (2 * c + d) ^ 2 * Real.sqrt 11 ^ 2 +
        2 * (6 * b + 5 * d) * (2 * c + d) * (Real.sqrt 3 * Real.sqrt 11)) / 12 := by ring
  rw [hexp, hs3, hs11, hs33, hmul]
  ring

noncomputable def ortho2 (θ : ℝ) (refl : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := if refl then -p.2 else p.2
  (Real.cos θ * p.1 - Real.sin θ * y, Real.sin θ * p.1 + Real.cos θ * y)

noncomputable def rigid2 (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  let q := ortho2 θ refl p
  (t.1 + q.1, t.2 + q.2)

theorem ortho2_add (θ : ℝ) (refl : Bool) (p q : ℝ × ℝ) :
    ortho2 θ refl (p.1 + q.1, p.2 + q.2) =
      ((ortho2 θ refl p).1 + (ortho2 θ refl q).1, (ortho2 θ refl p).2 + (ortho2 θ refl q).2) := by
  cases refl <;> ext <;> simp [ortho2] <;> ring

theorem ortho2_sub (θ : ℝ) (refl : Bool) (p q : ℝ × ℝ) :
    ortho2 θ refl (p.1 - q.1, p.2 - q.2) =
      ((ortho2 θ refl p).1 - (ortho2 θ refl q).1, (ortho2 θ refl p).2 - (ortho2 θ refl q).2) := by
  cases refl <;> ext <;> simp [ortho2] <;> ring

theorem ortho2_comp (θ1 θ2 : ℝ) (r1 r2 : Bool) (p : ℝ × ℝ) :
    ortho2 θ1 r1 (ortho2 θ2 r2 p) =
      ortho2 (if r1 then θ1 - θ2 else θ1 + θ2) (xor r1 r2) p := by
  cases r1 <;> cases r2 <;> ext <;>
    simp [ortho2, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring

theorem rigid2_comp (t1 t2 : ℝ × ℝ) (θ1 θ2 : ℝ) (r1 r2 : Bool) (p : ℝ × ℝ) :
    rigid2 t1 θ1 r1 (rigid2 t2 θ2 r2 p) =
      let s := ortho2 θ1 r1 t2
      rigid2 (t1.1 + s.1, t1.2 + s.2) (if r1 then θ1 - θ2 else θ1 + θ2) (xor r1 r2) p := by
  unfold rigid2
  rw [ortho2_add, ortho2_comp]
  ext <;> simp <;> ring

theorem sqDist2_rigid2 (t : ℝ × ℝ) (θ : ℝ) (refl : Bool) (p q : ℝ × ℝ) :
    sqDist2 (rigid2 t θ refl p) (rigid2 t θ refl q) = sqDist2 p q := by
  cases refl <;> simp only [rigid2, ortho2, sqDist2, Bool.false_eq_true, ↓reduceIte] <;>
    have hsc := Real.sin_sq_add_cos_sq θ <;>
    nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]

private lemma exists_rot_to_xAxis (v : ℝ × ℝ) (hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0) :
    ∃ θ : ℝ, ortho2 θ false v = (Real.sqrt (v.1 ^ 2 + v.2 ^ 2), 0) := by
  set r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hv.symm)
  have hr2 : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
  set c := v.1 / r
  set s := -v.2 / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; field_simp [hrpos.ne']; linarith
  have hc1 : c ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> nlinarith [sq_nonneg s]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, ?_⟩
    have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1.1 hc1.2
    have hsin : Real.sin (Real.arccos c) = s := by
      rw [Real.sin_arccos]
      have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [h1, Real.sqrt_sq hs]
    unfold ortho2; simp only [Bool.false_eq_true, ↓reduceIte, hcos, hsin, Prod.mk.injEq]
    dsimp only [c, s]; constructor <;> field_simp [hrpos.ne'] <;> nlinarith [hr2]
  · refine ⟨-Real.arccos c, ?_⟩
    have hcos : Real.cos (-Real.arccos c) = c := by rw [Real.cos_neg, Real.cos_arccos hc1.1 hc1.2]
    have hsin : Real.sin (-Real.arccos c) = s := by
      rw [Real.sin_neg, Real.sin_arccos]
      have h1 : 1 - c ^ 2 = s ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hs)]; ring
    unfold ortho2; simp only [Bool.false_eq_true, ↓reduceIte, hcos, hsin, Prod.mk.injEq]
    dsimp only [c, s]; constructor <;> field_simp [hrpos.ne'] <;> nlinarith [hr2]

theorem exists_rigid2_of_sqDist_eq {k : Nat} (u v : Fin k → ℝ × ℝ)
    (hdist : ∀ a b : Fin k, sqDist2 (u a) (u b) = sqDist2 (v a) (v b)) :
    ∃ (t : ℝ × ℝ) (θ : ℝ) (refl : Bool), ∀ a : Fin k, rigid2 t θ refl (u a) = v a := by
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨(0, 0), 0, false, fun a => Fin.elim0 a⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  let a0 : Fin k := ⟨0, hkpos⟩
  let u' : Fin k → ℝ × ℝ := fun a => ((u a).1 - (u a0).1, (u a).2 - (u a0).2)
  let v' : Fin k → ℝ × ℝ := fun a => ((v a).1 - (v a0).1, (v a).2 - (v a0).2)
  have hu'0 : u' a0 = (0, 0) := by simp [u']
  have hv'0 : v' a0 = (0, 0) := by simp [v']
  have hd' : ∀ a b : Fin k, sqDist2 (u' a) (u' b) = sqDist2 (v' a) (v' b) := fun a b => by
    have h := hdist a b; unfold sqDist2 at h ⊢; dsimp only [u', v']; linarith
  suffices horth : ∃ (θ : ℝ) (refl : Bool), ∀ a : Fin k, ortho2 θ refl (u' a) = v' a by
    rcases horth with ⟨θ, refl, hmap⟩
    let s := ortho2 θ refl (u a0)
    refine ⟨((v a0).1 - s.1, (v a0).2 - s.2), θ, refl, fun a => ?_⟩
    have h1 := hmap a
    have h2 : ortho2 θ refl (u' a) = ((ortho2 θ refl (u a)).1 - s.1, (ortho2 θ refl (u a)).2 - s.2) :=
      ortho2_sub θ refl (u a) (u a0)
    rw [h2] at h1
    have h1x := congrArg Prod.fst h1
    have h1y := congrArg Prod.snd h1
    dsimp only [v'] at h1x h1y
    ext <;> simp only [rigid2] <;> linarith
  by_cases hall0 : ∀ a : Fin k, (u' a).1 ^ 2 + (u' a).2 ^ 2 = 0
  · refine ⟨0, false, fun a => ?_⟩
    have hu0 := hall0 a
    have hv0 : (v' a).1 ^ 2 + (v' a).2 ^ 2 = 0 := by
      have h := hd' a a0; rw [hu'0, hv'0] at h; unfold sqDist2 at h; linarith
    have hux : (u' a).1 = 0 := by nlinarith [sq_nonneg (u' a).1, sq_nonneg (u' a).2]
    have huy : (u' a).2 = 0 := by nlinarith [sq_nonneg (u' a).1, sq_nonneg (u' a).2]
    have hvx : (v' a).1 = 0 := by nlinarith [sq_nonneg (v' a).1, sq_nonneg (v' a).2]
    have hvy : (v' a).2 = 0 := by nlinarith [sq_nonneg (v' a).1, sq_nonneg (v' a).2]
    unfold ortho2; ext <;> simp [hux, huy, hvx, hvy]
  · push Not at hall0
    rcases hall0 with ⟨a1, ha1⟩
    have hv1 : (v' a1).1 ^ 2 + (v' a1).2 ^ 2 = (u' a1).1 ^ 2 + (u' a1).2 ^ 2 := by
      have h := hd' a1 a0; rw [hu'0, hv'0] at h; unfold sqDist2 at h; linarith
    obtain ⟨θu, hθu⟩ := exists_rot_to_xAxis (u' a1) ha1
    obtain ⟨θv, hθv⟩ := exists_rot_to_xAxis (v' a1) (by rw [hv1]; exact ha1)
    let U : Fin k → ℝ × ℝ := fun a => ortho2 θu false (u' a)
    let V : Fin k → ℝ × ℝ := fun a => ortho2 θv false (v' a)
    set r := Real.sqrt ((u' a1).1 ^ 2 + (u' a1).2 ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) ha1.symm)
    have hUa1 : U a1 = (r, 0) := hθu
    have hVa1 : V a1 = (r, 0) := by dsimp only [V]; rw [hθv, hv1]
    have hUV_dist : ∀ a b : Fin k, sqDist2 (U a) (U b) = sqDist2 (V a) (V b) := fun a b => by
      have h1 := sqDist2_rigid2 (0, 0) θu false (u' a) (u' b)
      have h2 := sqDist2_rigid2 (0, 0) θv false (v' a) (v' b)
      have h3 := hd' a b
      simp only [rigid2, zero_add] at h1 h2
      dsimp only [U, V]; linarith
    have hU0 : U a0 = (0, 0) := by dsimp only [U]; rw [hu'0]; simp [ortho2]
    have hV0 : V a0 = (0, 0) := by dsimp only [V]; rw [hv'0]; simp [ortho2]
    have hxeq : ∀ a : Fin k, (U a).1 = (V a).1 := fun a => by
      have h0 := hUV_dist a a0; rw [hU0, hV0] at h0; unfold sqDist2 at h0
      have h1 := hUV_dist a a1; rw [hUa1, hVa1] at h1; unfold sqDist2 at h1
      have h2r : 2 * r * (U a).1 = 2 * r * (V a).1 := by nlinarith
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hrpos.ne') h2r
    have hyeq_sq : ∀ a : Fin k, (U a).2 ^ 2 = (V a).2 ^ 2 := fun a => by
      have h0 := hUV_dist a a0; rw [hU0, hV0] at h0; unfold sqDist2 at h0
      rw [hxeq a] at h0; simp only [sub_zero] at h0; linarith
    have hUV_orth : ∃ refl : Bool, ∀ a : Fin k, ortho2 0 refl (U a) = V a := by
      by_cases hy0 : ∀ a : Fin k, (U a).2 = 0
      · refine ⟨false, fun a => ?_⟩
        have hvy : (V a).2 = 0 := by have := hyeq_sq a; rw [hy0 a] at this; nlinarith [sq_nonneg (V a).2]
        unfold ortho2; ext <;> simp [hxeq a, hy0 a, hvy]
      · push Not at hy0
        rcases hy0 with ⟨a2, ha2⟩
        have hpm : (U a2).2 = (V a2).2 ∨ (U a2).2 = -(V a2).2 := by
          have := hyeq_sq a2
          have hfact : ((U a2).2 - (V a2).2) * ((U a2).2 + (V a2).2) = 0 := by nlinarith
          rcases mul_eq_zero.mp hfact with h1 | h2
          · left; linarith
          · right; linarith
        rcases hpm with hpos | hneg
        · refine ⟨false, fun a => ?_⟩
          have hd2 := hUV_dist a a2; unfold sqDist2 at hd2
          have hy : (U a).2 = (V a).2 := by
            have hprod : (U a).2 * (U a2).2 = (V a).2 * (U a2).2 := by
              have hx1 := hxeq a; have hx2 := hxeq a2; have hy1 := hyeq_sq a; have hy2 := hyeq_sq a2
              rw [hx1, hx2, ← hpos] at hd2; linarith
            exact mul_right_cancel₀ ha2 hprod
          unfold ortho2; ext <;> simp [hxeq a, hy]
        · refine ⟨true, fun a => ?_⟩
          have hd2 := hUV_dist a a2; unfold sqDist2 at hd2
          have hy : -(U a).2 = (V a).2 := by
            have hprod : (-(U a).2) * (U a2).2 = (V a).2 * (U a2).2 := by
              have hx1 := hxeq a; have hx2 := hxeq a2; have hy1 := hyeq_sq a; have hy2 := hyeq_sq a2
              have hv2 : (V a2).2 = -(U a2).2 := by linarith
              rw [hx1, hx2, hv2] at hd2; linarith
            exact mul_right_cancel₀ ha2 hprod
          unfold ortho2; ext <;> simp [hxeq a, hy]
    rcases hUV_orth with ⟨refl, hmap⟩
    refine ⟨if refl then -θv - θu else -θv + θu, refl, fun a => ?_⟩
    have h1 := hmap a
    have hinv : ortho2 (-θv) false (V a) = v' a := by
      dsimp only [V]; rw [ortho2_comp]; simp [ortho2]
    rw [← hinv, ← h1]
    dsimp only [U]
    rw [ortho2_comp, ortho2_comp]
    cases refl <;> simp [sub_eq_add_neg, add_comm]

end C100a
