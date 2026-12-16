module

public import C100a.FixedIv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import C100a.SwarCoreSound


@[expose] public section

namespace C100a

open Finset Set

noncomputable def cosSum (n : Nat) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

noncomputable def sinSum (n : Nat) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private lemma hasDerivAt_sinSum : ∀ (n : Nat) (x : ℝ), HasDerivAt (sinSum n) (cosSum n x) x
  | 0, x => by
      have hf : sinSum 0 = fun _ => (0 : ℝ) := by funext t; unfold sinSum; simp
      have hv : cosSum 0 x = 0 := by unfold cosSum; simp
      rw [hf, hv]; exact hasDerivAt_const x 0
  | n + 1, x => by
      have ih := hasDerivAt_sinSum n x
      have hp : HasDerivAt (fun t : ℝ => t ^ (2 * n + 1)) (((2 * n + 1 : Nat) : ℝ) * x ^ (2 * n)) x := by
        simpa using hasDerivAt_pow (2 * n + 1) x
      have hterm : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
          ((-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ)) x := by
        have h1 := (hp.const_mul ((-1 : ℝ) ^ n)).div_const (((2 * n + 1).factorial : ℝ))
        have heq : (-1 : ℝ) ^ n * (((2 * n + 1 : Nat) : ℝ) * x ^ (2 * n)) / ((2 * n + 1).factorial : ℝ) =
            (-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
          have hf : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne : ((2 * n + 1 : Nat) : ℝ) ≠ 0 := by positivity
          rw [Nat.factorial_succ]; push_cast; field_simp
        rw [heq] at h1; exact h1
      have hfn : sinSum (n + 1) = fun t => sinSum n t + (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
        funext t; unfold sinSum; rw [Finset.sum_range_succ]
      have hval : cosSum (n + 1) x = cosSum n x + (-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
        unfold cosSum; rw [Finset.sum_range_succ]
      rw [hfn, hval]; exact ih.add hterm

private lemma hasDerivAt_cosSum_succ : ∀ (n : Nat) (x : ℝ), HasDerivAt (cosSum (n + 1)) (-sinSum n x) x
  | 0, x => by
      have hf : cosSum 1 = fun _ => (1 : ℝ) := by funext t; unfold cosSum; simp
      have hv : -sinSum 0 x = 0 := by unfold sinSum; simp
      rw [hf, hv]; exact hasDerivAt_const x 1
  | n + 1, x => by
      have ih := hasDerivAt_cosSum_succ n x
      have hp : HasDerivAt (fun t : ℝ => t ^ (2 * (n + 1))) (((2 * (n + 1) : Nat) : ℝ) * x ^ (2 * n + 1)) x := by
        simpa [Nat.mul_add] using hasDerivAt_pow (2 * (n + 1)) x
      have hterm : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ))
          (-((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) x := by
        have h1 := (hp.const_mul ((-1 : ℝ) ^ (n + 1))).div_const (((2 * (n + 1)).factorial : ℝ))
        have heq : (-1 : ℝ) ^ (n + 1) * (((2 * (n + 1) : Nat) : ℝ) * x ^ (2 * n + 1)) / ((2 * (n + 1)).factorial : ℝ) =
            -((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
          have hf2 : (2 * (n + 1)).factorial = (2 * (n + 1)) * (2 * n + 1).factorial := by
            simpa [Nat.mul_add] using Nat.factorial_succ (2 * n + 1)
          have hne1 : ((2 * (n + 1) : Nat) : ℝ) ≠ 0 := by positivity
          have hne2 : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [hf2, pow_succ]; push_cast; field_simp
        rw [heq] at h1; exact h1
      have hfn : cosSum (n + 2) = fun t => cosSum (n + 1) t + (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
        funext t; unfold cosSum; rw [Finset.sum_range_succ]
      have hval : -sinSum (n + 1) x = -sinSum n x + -((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
        unfold sinSum; rw [Finset.sum_range_succ]; ring
      rw [hfn, hval]; exact ih.add hterm

private lemma trig_alt_step_cos_to_sin {n : Nat} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc (0 : ℝ) x, Real.cos t ≤ cosSum n t) : Real.sin x ≤ sinSum n x := by
  have h1 : ∫ t in (0 : ℝ)..x, Real.cos t = Real.sin x := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t) (Real.continuous_cos.intervalIntegrable 0 x)
  have h2 : ∫ t in (0 : ℝ)..x, cosSum n t = sinSum n x := by
    have hcont : Continuous (cosSum n) := by unfold cosSum; fun_prop
    have h0 : sinSum n 0 = 0 := by unfold sinSum; simp
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_sinSum n t) (hcont.intervalIntegrable 0 x)
  rw [← h1, ← h2]
  exact intervalIntegral.integral_mono_on hx (Real.continuous_cos.intervalIntegrable 0 x)
    ((by unfold cosSum; fun_prop : Continuous (cosSum n)).intervalIntegrable 0 x) h

private lemma trig_alt_step_cos_to_sin_ge {n : Nat} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc (0 : ℝ) x, cosSum n t ≤ Real.cos t) : sinSum n x ≤ Real.sin x := by
  have h1 : ∫ t in (0 : ℝ)..x, Real.cos t = Real.sin x := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t) (Real.continuous_cos.intervalIntegrable 0 x)
  have h2 : ∫ t in (0 : ℝ)..x, cosSum n t = sinSum n x := by
    have hcont : Continuous (cosSum n) := by unfold cosSum; fun_prop
    have h0 : sinSum n 0 = 0 := by unfold sinSum; simp
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_sinSum n t) (hcont.intervalIntegrable 0 x)
  rw [← h1, ← h2]
  exact intervalIntegral.integral_mono_on hx
    ((by unfold cosSum; fun_prop : Continuous (cosSum n)).intervalIntegrable 0 x)
    (Real.continuous_cos.intervalIntegrable 0 x) h

private lemma trig_alt_step_sin_to_cos_ge {n : Nat} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc (0 : ℝ) x, Real.sin t ≤ sinSum n t) :
    cosSum (n + 1) x ≤ Real.cos x := by
  have hcont_s : Continuous (fun t : ℝ => -Real.sin t) := by fun_prop
  have hcont_p : Continuous (fun t : ℝ => -sinSum n t) := by unfold sinSum; fun_prop
  have h1 : ∫ t in (0 : ℝ)..x, (-Real.sin t) = Real.cos x - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_cos t) (hcont_s.intervalIntegrable 0 x)
  have h2 : ∫ t in (0 : ℝ)..x, (-sinSum n t) = cosSum (n + 1) x - 1 := by
    have h0 : cosSum (n + 1) 0 = 1 := by unfold cosSum; rw [Finset.sum_range_succ']; simp
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_cosSum_succ n t) (hcont_p.intervalIntegrable 0 x)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (hcont_p.intervalIntegrable 0 x) (hcont_s.intervalIntegrable 0 x) (fun t ht => neg_le_neg (h t ht))
  rw [h1, h2] at hmono; linarith

private lemma trig_alt_step_sin_to_cos_le {n : Nat} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ t ∈ Icc (0 : ℝ) x, sinSum n t ≤ Real.sin t) :
    Real.cos x ≤ cosSum (n + 1) x := by
  have hcont_s : Continuous (fun t : ℝ => -Real.sin t) := by fun_prop
  have hcont_p : Continuous (fun t : ℝ => -sinSum n t) := by unfold sinSum; fun_prop
  have h1 : ∫ t in (0 : ℝ)..x, (-Real.sin t) = Real.cos x - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_cos t) (hcont_s.intervalIntegrable 0 x)
  have h2 : ∫ t in (0 : ℝ)..x, (-sinSum n t) = cosSum (n + 1) x - 1 := by
    have h0 : cosSum (n + 1) 0 = 1 := by unfold cosSum; rw [Finset.sum_range_succ']; simp
    simpa [h0] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_cosSum_succ n t) (hcont_p.intervalIntegrable 0 x)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (hcont_s.intervalIntegrable 0 x) (hcont_p.intervalIntegrable 0 x) (fun t ht => neg_le_neg (h t ht))
  rw [h1, h2] at hmono; linarith

theorem trig_alternating_bounds :
    ∀ k : Nat, ∀ x : ℝ, 0 ≤ x →
      Real.cos x ≤ cosSum (2 * k + 1) x ∧
      Real.sin x ≤ sinSum (2 * k + 1) x ∧
      cosSum (2 * k + 2) x ≤ Real.cos x ∧
      sinSum (2 * k + 2) x ≤ Real.sin x
  | 0, x, hx => by
      have hc1 : ∀ t : ℝ, Real.cos t ≤ cosSum 1 t := fun t => by unfold cosSum; simpa using Real.cos_le_one t
      have hs1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinSum 1 t :=
        fun t ht => trig_alt_step_cos_to_sin ht (fun s _ => hc1 s)
      have hc2 : ∀ t : ℝ, 0 ≤ t → cosSum 2 t ≤ Real.cos t :=
        fun t ht => trig_alt_step_sin_to_cos_ge ht (fun s hs => hs1 s hs.1)
      have hs2 : sinSum 2 x ≤ Real.sin x :=
        trig_alt_step_cos_to_sin_ge hx (fun s hs => hc2 s hs.1)
      exact ⟨hc1 x, hs1 x hx, hc2 x hx, hs2⟩
  | k + 1, x, hx => by
      have ih := trig_alternating_bounds k
      have hc1 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosSum (2 * (k + 1) + 1) t :=
        fun t ht => by
          have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
          rw [this]
          exact trig_alt_step_sin_to_cos_le ht (fun s hs => (ih s hs.1).2.2.2)
      have hs1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinSum (2 * (k + 1) + 1) t :=
        fun t ht => trig_alt_step_cos_to_sin ht (fun s hs => hc1 s hs.1)
      have hc2 : ∀ t : ℝ, 0 ≤ t → cosSum (2 * (k + 1) + 2) t ≤ Real.cos t :=
        fun t ht => trig_alt_step_sin_to_cos_ge ht (fun s hs => hs1 s hs.1)
      have hs2 : sinSum (2 * (k + 1) + 2) x ≤ Real.sin x :=
        trig_alt_step_cos_to_sin_ge hx (fun s hs => hc2 s hs.1)
      exact ⟨hc1 x hx, hs1 x hx, hc2 x hx, hs2⟩

theorem pi_bracket_of_cos {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (hca : 0 < Real.cos a) (hcb : Real.cos b < 0) :
    2 * a < Real.pi ∧ Real.pi < 2 * b := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hhalf_mem : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith⟩
  have ha_mem : a ∈ Icc (0 : ℝ) Real.pi := ⟨ha0, le_trans ha2 hpi2⟩
  have hb_mem : b ∈ Icc (0 : ℝ) Real.pi := ⟨hb0, le_trans hb2 hpi2⟩
  have hlt1 : a < Real.pi / 2 := by
    by_contra h; have hge : Real.pi / 2 ≤ a := not_lt.mp h
    have : Real.cos a ≤ Real.cos (Real.pi / 2) := Real.strictAntiOn_cos.antitoneOn hhalf_mem ha_mem hge
    rw [Real.cos_pi_div_two] at this; linarith
  have hlt2 : Real.pi / 2 < b := by
    by_contra h; have hle : b ≤ Real.pi / 2 := not_lt.mp h
    have : Real.cos (Real.pi / 2) ≤ Real.cos b := Real.strictAntiOn_cos.antitoneOn hb_mem hhalf_mem hle
    rw [Real.cos_pi_div_two] at this; linarith
  exact ⟨by linarith, by linarith⟩

def cosSumLoop (base : Nat) (x2 : FixedIv) : Nat → Nat → FixedIv → FixedIv → FixedIv × FixedIv
  | 0, _, term, acc => (term, acc)
  | rem + 1, j, term, acc =>
      let acc' := if j % 2 == 0 then acc.add term else acc.sub term
      let term' := (term.mul base x2).divNat ((2 * j + 1) * (2 * j + 2))
      cosSumLoop base x2 rem (j + 1) term' acc'

def sinSumLoop (base : Nat) (x2 : FixedIv) : Nat → Nat → FixedIv → FixedIv → FixedIv × FixedIv
  | 0, _, term, acc => (term, acc)
  | rem + 1, j, term, acc =>
      let acc' := if j % 2 == 0 then acc.add term else acc.sub term
      let term' := (term.mul base x2).divNat ((2 * j + 2) * (2 * j + 3))
      sinSumLoop base x2 rem (j + 1) term' acc'

def cosNonnegIv (base k : Nat) (u : FixedIv) : FixedIv :=
  let x2 := u.sqr base
  let r := cosSumLoop base x2 (2 * k + 1) 0 (FixedIv.ofInt base 1) (FixedIv.ofInt base 0)
  ⟨(r.2.sub r.1).lo, r.2.hi⟩

def sinNonnegIv (base k : Nat) (u : FixedIv) : FixedIv :=
  let x2 := u.sqr base
  let r := sinSumLoop base x2 (2 * k + 1) 0 u (FixedIv.ofInt base 0)
  ⟨(r.2.sub r.1).lo, r.2.hi⟩

private lemma neg_one_pow_branch (j : Nat) (v : ℝ) :
    (-1 : ℝ) ^ j * v = if j % 2 == 0 then v else -v := by
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have h1 : (m + m) % 2 = 0 := by omega
    have h2 : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp [h1, h2]
  · subst hm
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp [h1, h2]

private theorem cosSumLoop_sound {base : Nat} (hb : 0 < base) {x2 : FixedIv} {x : ℝ}
    (hx2 : x2.contains base (x ^ 2)) :
    ∀ (steps j : Nat) (term acc : FixedIv),
      term.contains base (x ^ (2 * j) / ((2 * j).factorial : ℝ)) →
      acc.contains base (cosSum j x) →
      let r := cosSumLoop base x2 steps j term acc
      r.1.contains base (x ^ (2 * (j + steps)) / ((2 * (j + steps)).factorial : ℝ)) ∧
      r.2.contains base (cosSum (j + steps) x)
  | 0, j, term, acc, ht, ha => by simpa [cosSumLoop] using ⟨ht, ha⟩
  | steps + 1, j, term, acc, ht, ha => by
      have ha' : (if j % 2 == 0 then acc.add term else acc.sub term).contains base (cosSum (j + 1) x) := by
        have hstep : cosSum (j + 1) x =
            if j % 2 == 0 then cosSum j x + x ^ (2 * j) / ((2 * j).factorial : ℝ)
            else cosSum j x - x ^ (2 * j) / ((2 * j).factorial : ℝ) := by
          unfold cosSum
          rw [Finset.sum_range_succ, mul_div_assoc, neg_one_pow_branch]
          split_ifs <;> ring
        rw [hstep]
        split_ifs
        · exact FixedIv.add_sound ha ht
        · exact FixedIv.sub_sound ha ht
      have ht' : ((term.mul base x2).divNat ((2 * j + 1) * (2 * j + 2))).contains base
          (x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ)) := by
        have hmul := FixedIv.mul_sound hb ht hx2
        have hdiv := FixedIv.divNat_sound (d := (2 * j + 1) * (2 * j + 2)) hb (Nat.mul_pos (by omega) (by omega)) hmul
        have heq : x ^ (2 * j) / ((2 * j).factorial : ℝ) * x ^ 2 / (((2 * j + 1) * (2 * j + 2) : Nat) : ℝ) =
            x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
          have hf1 : (2 * (j + 1)).factorial = (2 * j + 2) * (2 * j + 1) * (2 * j).factorial := by
            have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
            rw [h2, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hp : x ^ (2 * j) * x ^ 2 = x ^ (2 * (j + 1)) := by ring
          have hne1 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : (((2 * j + 1) * (2 * j + 2) : Nat) : ℝ) ≠ 0 := by positivity
          rw [hf1, ← hp]; push_cast; field_simp
        rw [heq] at hdiv; exact hdiv
      have hrec := cosSumLoop_sound hb hx2 steps (j + 1)
        ((term.mul base x2).divNat ((2 * j + 1) * (2 * j + 2)))
        (if j % 2 == 0 then acc.add term else acc.sub term) ht' ha'
      have hj : j + 1 + steps = j + (steps + 1) := by omega
      simpa [cosSumLoop, hj] using hrec

private theorem sinSumLoop_sound {base : Nat} (hb : 0 < base) {x2 : FixedIv} {x : ℝ}
    (hx2 : x2.contains base (x ^ 2)) :
    ∀ (steps j : Nat) (term acc : FixedIv),
      term.contains base (x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) →
      acc.contains base (sinSum j x) →
      let r := sinSumLoop base x2 steps j term acc
      r.1.contains base (x ^ (2 * (j + steps) + 1) / ((2 * (j + steps) + 1).factorial : ℝ)) ∧
      r.2.contains base (sinSum (j + steps) x)
  | 0, j, term, acc, ht, ha => by simpa [sinSumLoop] using ⟨ht, ha⟩
  | steps + 1, j, term, acc, ht, ha => by
      have ha' : (if j % 2 == 0 then acc.add term else acc.sub term).contains base (sinSum (j + 1) x) := by
        have hstep : sinSum (j + 1) x =
            if j % 2 == 0 then sinSum j x + x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
            else sinSum j x - x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
          unfold sinSum
          rw [Finset.sum_range_succ, mul_div_assoc, neg_one_pow_branch]
          split_ifs <;> ring
        rw [hstep]
        split_ifs
        · exact FixedIv.add_sound ha ht
        · exact FixedIv.sub_sound ha ht
      have ht' : ((term.mul base x2).divNat ((2 * j + 2) * (2 * j + 3))).contains base
          (x ^ (2 * (j + 1) + 1) / ((2 * (j + 1) + 1).factorial : ℝ)) := by
        have hmul := FixedIv.mul_sound hb ht hx2
        have hdiv := FixedIv.divNat_sound (d := (2 * j + 2) * (2 * j + 3)) hb (Nat.mul_pos (by omega) (by omega)) hmul
        have heq : x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) * x ^ 2 / (((2 * j + 2) * (2 * j + 3) : Nat) : ℝ) =
            x ^ (2 * (j + 1) + 1) / ((2 * (j + 1) + 1).factorial : ℝ) := by
          have hf1 : (2 * (j + 1) + 1).factorial = (2 * j + 3) * (2 * j + 2) * (2 * j + 1).factorial := by
            have h2 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
            rw [h2, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hp : x ^ (2 * j + 1) * x ^ 2 = x ^ (2 * (j + 1) + 1) := by ring
          have hne1 : ((2 * j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : (((2 * j + 2) * (2 * j + 3) : Nat) : ℝ) ≠ 0 := by positivity
          rw [hf1, ← hp]; push_cast; field_simp
        rw [heq] at hdiv; exact hdiv
      have hrec := sinSumLoop_sound hb hx2 steps (j + 1)
        ((term.mul base x2).divNat ((2 * j + 2) * (2 * j + 3)))
        (if j % 2 == 0 then acc.add term else acc.sub term) ht' ha'
      have hj : j + 1 + steps = j + (steps + 1) := by omega
      simpa [sinSumLoop, hj] using hrec

theorem cosNonnegIv_sound {base k : Nat} (hb : 0 < base) {u : FixedIv} {x : ℝ}
    (hx0 : 0 ≤ x) (hu : u.contains base x) :
    (cosNonnegIv base k u).contains base (Real.cos x) := by
  have hx2 : (u.sqr base).contains base (x ^ 2) := by simpa [sq] using FixedIv.sqr_sound hb hu
  have ht0 : (FixedIv.ofInt base 1).contains base (x ^ (2 * 0) / ((2 * 0).factorial : ℝ)) := by
    simpa using FixedIv.ofInt_sound hb 1
  have ha0 : (FixedIv.ofInt base 0).contains base (cosSum 0 x) := by
    unfold cosSum; simpa using FixedIv.ofInt_sound hb 0
  have hloop := cosSumLoop_sound hb hx2 (2 * k + 1) 0 (FixedIv.ofInt base 1) (FixedIv.ofInt base 0) ht0 ha0
  simp only [Nat.zero_add] at hloop
  have hsub := FixedIv.sub_sound hloop.2 hloop.1
  have hcs2 : cosSum (2 * k + 1) x - x ^ (2 * (2 * k + 1)) / ((2 * (2 * k + 1)).factorial : ℝ) =
      cosSum (2 * k + 2) x := by
    unfold cosSum
    have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    conv_rhs => rw [h2, Finset.sum_range_succ]
    have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hneg]; ring
  rw [hcs2] at hsub
  have halt := trig_alternating_bounds k x hx0
  exact ⟨le_trans hsub.1 halt.2.2.1, le_trans halt.1 hloop.2.2⟩

theorem sinNonnegIv_sound {base k : Nat} (hb : 0 < base) {u : FixedIv} {x : ℝ}
    (hx0 : 0 ≤ x) (hu : u.contains base x) :
    (sinNonnegIv base k u).contains base (Real.sin x) := by
  have hx2 : (u.sqr base).contains base (x ^ 2) := by simpa [sq] using FixedIv.sqr_sound hb hu
  have ht0 : u.contains base (x ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ)) := by simpa using hu
  have ha0 : (FixedIv.ofInt base 0).contains base (sinSum 0 x) := by
    unfold sinSum; simpa using FixedIv.ofInt_sound hb 0
  have hloop := sinSumLoop_sound hb hx2 (2 * k + 1) 0 u (FixedIv.ofInt base 0) ht0 ha0
  simp only [Nat.zero_add] at hloop
  have hsub := FixedIv.sub_sound hloop.2 hloop.1
  have hss2 : sinSum (2 * k + 1) x - x ^ (2 * (2 * k + 1) + 1) / ((2 * (2 * k + 1) + 1).factorial : ℝ) =
      sinSum (2 * k + 2) x := by
    unfold sinSum
    have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    conv_rhs => rw [h2, Finset.sum_range_succ]
    have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hneg]; ring
  rw [hss2] at hsub
  have halt := trig_alternating_bounds k x hx0
  exact ⟨le_trans hsub.1 halt.2.2.2, le_trans halt.2.1 hloop.2.2⟩

def checkPiHalfIv (base k : Nat) (a b : Int) : Bool :=
  let ca := cosNonnegIv base k (FixedIv.point a)
  let cb := cosNonnegIv base k (FixedIv.point b)
  decide (0 ≤ a ∧ a ≤ 2 * (base : Int) ∧ 0 ≤ b ∧ b ≤ 2 * (base : Int) ∧ 0 < ca.lo ∧ cb.hi < 0)

theorem checkPiHalfIv_sound {base k : Nat} (hb : 0 < base) {a b : Int}
    (hchk : checkPiHalfIv base k a b = true) :
    (⟨2 * a, 2 * b⟩ : FixedIv).contains base Real.pi := by
  unfold checkPiHalfIv at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨ha0, ha2, hb0, hb2, hca, hcb⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have ha0r : 0 ≤ fixedVal base a := div_nonneg (by exact_mod_cast ha0) hbr.le
  have hb0r : 0 ≤ fixedVal base b := div_nonneg (by exact_mod_cast hb0) hbr.le
  have ha2r : fixedVal base a ≤ 2 := by
    unfold fixedVal; rw [div_le_iff₀ hbr]; exact_mod_cast ha2
  have hb2r : fixedVal base b ≤ 2 := by
    unfold fixedVal; rw [div_le_iff₀ hbr]; exact_mod_cast hb2
  have hcos_a := cosNonnegIv_sound (k := k) hb ha0r (FixedIv.point_sound base a)
  have hcos_b := cosNonnegIv_sound (k := k) hb hb0r (FixedIv.point_sound base b)
  have hca_r : 0 < Real.cos (fixedVal base a) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hca) hbr) hcos_a.1
  have hcb_r : Real.cos (fixedVal base b) < 0 :=
    lt_of_le_of_lt hcos_b.2 (div_neg_of_neg_of_pos (by exact_mod_cast hcb) hbr)
  have hpi := pi_bracket_of_cos ha0r ha2r hb0r hb2r hca_r hcb_r
  unfold FixedIv.contains fixedVal at *
  push_cast
  constructor <;> [rw [mul_div_assoc]; rw [mul_div_assoc]] <;> linarith

def checkAtanNonnegIv (base k : Nat) (x y : FixedIv) : Bool :=
  let sLo := sinNonnegIv base k (FixedIv.point y.lo)
  let cLo := cosNonnegIv base k (FixedIv.point y.lo)
  let sHi := sinNonnegIv base k (FixedIv.point y.hi)
  let cHi := cosNonnegIv base k (FixedIv.point y.hi)
  let xCLo := (FixedIv.point x.lo).mul base cLo
  let xCHi := (FixedIv.point x.hi).mul base cHi
  decide (0 ≤ y.lo ∧ y.lo ≤ y.hi ∧ y.hi ≤ 2 * (base : Int) ∧
    0 < cLo.lo ∧ 0 < cHi.lo ∧ sLo.hi ≤ xCLo.lo ∧ xCHi.hi ≤ sHi.lo)

theorem checkAtanNonnegIv_sound {base k : Nat} (hb : 0 < base) {x y : FixedIv} {r : ℝ}
    (hx : x.contains base r) (hchk : checkAtanNonnegIv base k x y = true) :
    y.contains base (Real.arctan r) := by
  unfold checkAtanNonnegIv at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hy0, hylh, hy2, hcLo_pos, hcHi_pos, hle1, hle2⟩
  have hbr : (0 : ℝ) < (base : ℝ) := Nat.cast_pos.mpr hb
  have hylo0 : 0 ≤ fixedVal base y.lo := div_nonneg (by exact_mod_cast hy0) hbr.le
  have hyhi0 : 0 ≤ fixedVal base y.hi := div_nonneg (by exact_mod_cast (le_trans hy0 hylh)) hbr.le
  have hyhi2 : fixedVal base y.hi ≤ 2 := by
    unfold fixedVal; rw [div_le_iff₀ hbr]; exact_mod_cast hy2
  have hylo2 : fixedVal base y.lo ≤ 2 := le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hylh) hbr.le) hyhi2
  have hsLo := sinNonnegIv_sound (k := k) hb hylo0 (FixedIv.point_sound base y.lo)
  have hcLo := cosNonnegIv_sound (k := k) hb hylo0 (FixedIv.point_sound base y.lo)
  have hsHi := sinNonnegIv_sound (k := k) hb hyhi0 (FixedIv.point_sound base y.hi)
  have hcHi := cosNonnegIv_sound (k := k) hb hyhi0 (FixedIv.point_sound base y.hi)
  have hcLo_r : 0 < Real.cos (fixedVal base y.lo) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hcLo_pos) hbr) hcLo.1
  have hcHi_r : 0 < Real.cos (fixedVal base y.hi) :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hcHi_pos) hbr) hcHi.1
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlo_lt_pi2 : fixedVal base y.lo < Real.pi / 2 := by
    by_contra h; have hge : Real.pi / 2 ≤ fixedVal base y.lo := not_lt.mp h
    have h1 := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hylo0, le_trans hylo2 hpi2⟩ hge
    rw [Real.cos_pi_div_two] at h1; linarith
  have hhi_lt_pi2 : fixedVal base y.hi < Real.pi / 2 := by
    by_contra h; have hge : Real.pi / 2 ≤ fixedVal base y.hi := not_lt.mp h
    have h1 := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hyhi0, le_trans hyhi2 hpi2⟩ hge
    rw [Real.cos_pi_div_two] at h1; linarith
  have hxCLo := FixedIv.mul_sound hb (FixedIv.point_sound base x.lo) hcLo
  have hxCHi := FixedIv.mul_sound hb (FixedIv.point_sound base x.hi) hcHi
  have hsin_le : Real.sin (fixedVal base y.lo) ≤ r * Real.cos (fixedVal base y.lo) := by
    calc Real.sin (fixedVal base y.lo)
        ≤ fixedVal base (sinNonnegIv base k (FixedIv.point y.lo)).hi := hsLo.2
      _ ≤ fixedVal base ((FixedIv.point x.lo).mul base (cosNonnegIv base k (FixedIv.point y.lo))).lo :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle1) hbr.le
      _ ≤ fixedVal base x.lo * Real.cos (fixedVal base y.lo) := hxCLo.1
      _ ≤ r * Real.cos (fixedVal base y.lo) := mul_le_mul_of_nonneg_right hx.1 hcLo_r.le
  have hle_sin : r * Real.cos (fixedVal base y.hi) ≤ Real.sin (fixedVal base y.hi) := by
    calc r * Real.cos (fixedVal base y.hi)
        ≤ fixedVal base x.hi * Real.cos (fixedVal base y.hi) := mul_le_mul_of_nonneg_right hx.2 hcHi_r.le
      _ ≤ fixedVal base ((FixedIv.point x.hi).mul base (cosNonnegIv base k (FixedIv.point y.hi))).hi := hxCHi.2
      _ ≤ fixedVal base (sinNonnegIv base k (FixedIv.point y.hi)).lo :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle2) hbr.le
      _ ≤ Real.sin (fixedVal base y.hi) := hsHi.1
  have htan_lo : Real.tan (fixedVal base y.lo) ≤ Real.tan (Real.arctan r) := by
    rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_le_iff₀ hcLo_r]; exact hsin_le
  have htan_hi : Real.tan (Real.arctan r) ≤ Real.tan (fixedVal base y.hi) := by
    rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, le_div_iff₀ hcHi_r]; exact hle_sin
  have hmem_a : Real.arctan r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan r, Real.arctan_lt_pi_div_two r⟩
  have hmem_lo : fixedVal base y.lo ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hlo_lt_pi2⟩
  have hmem_hi : fixedVal base y.hi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hhi_lt_pi2⟩
  constructor
  · exact (Real.strictMonoOn_tan.le_iff_le hmem_lo hmem_a).mp htan_lo
  · exact (Real.strictMonoOn_tan.le_iff_le hmem_a hmem_hi).mp htan_hi

end C100a
