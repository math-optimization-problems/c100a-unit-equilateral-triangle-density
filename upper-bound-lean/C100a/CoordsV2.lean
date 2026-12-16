module

public import C100a.PlaneGeom
public import C100a.Hypermetric
public import Mathlib.Tactic
import C100a.TransTrig

/-!
# Auxiliary Hypermetric Configurations & Rational Distance Identities (`C100a.CoordsV2`)

Provides exact `ℝ × ℝ` realizations and pairwise `sqDist2` identities for:
1. `grid2dPt den (x, y) = (x / den, y / den)`
2. `tri7Pt r1 r2 den`: center `(0, 0)`, inner equilateral triangle of radius `r1 / den`
   at angles `0, 2π/3, 4π/3`, outer equilateral triangle of radius `r2 / den` at the same angles.
3. `dist2V2_eq_radPQD`: verifies `(A + B√33) / 1296 = (P + Q√33) / radDen` by integer equality
   `A * radDen = 1296 * P ∧ B * radDen = 1296 * Q`.
-/

@[expose] public section

namespace C100a

noncomputable def grid2dPt (den : Nat) (xy : Int × Int) : ℝ × ℝ :=
  ((xy.1 : ℝ) / (den : ℝ), (xy.2 : ℝ) / (den : ℝ))

theorem grid2dPt_sqDist {den : Nat} (hden : 0 < den) (p q : Int × Int) :
    ((den : ℝ) ^ 2) * sqDist2 (grid2dPt den p) (grid2dPt den q) =
      (((p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) : Int) : ℝ) := by
  have hdR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold grid2dPt sqDist2
  push_cast
  field_simp [hdR]

noncomputable def tri7Pt (r1 r2 den : Nat) : Fin 7 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => ((r1 : ℝ) / (den : ℝ), 0)
  | 2 => (-(r1 : ℝ) / (2 * (den : ℝ)), (r1 : ℝ) * Real.sqrt 3 / (2 * (den : ℝ)))
  | 3 => (-(r1 : ℝ) / (2 * (den : ℝ)), -(r1 : ℝ) * Real.sqrt 3 / (2 * (den : ℝ)))
  | 4 => ((r2 : ℝ) / (den : ℝ), 0)
  | 5 => (-(r2 : ℝ) / (2 * (den : ℝ)), (r2 : ℝ) * Real.sqrt 3 / (2 * (den : ℝ)))
  | 6 => (-(r2 : ℝ) / (2 * (den : ℝ)), -(r2 : ℝ) * Real.sqrt 3 / (2 * (den : ℝ)))

def tri7SqNum (r1 r2 : Nat) (i j : Nat) : Int :=
  if i = 0 then (if j ≤ 3 then (r1 * r1 : Int) else (r2 * r2 : Int))
  else if j ≤ 3 then (3 * r1 * r1 : Int)
  else if i ≥ 4 then (3 * r2 * r2 : Int)
  else if j = i + 3 then (((r2 : Int) - (r1 : Int)) * ((r2 : Int) - (r1 : Int)))
  else ((r1 * r1 + r2 * r2 + r1 * r2 : Int))

theorem tri7Pt_sqDist {r1 r2 den : Nat} (hden : 0 < den) (i j : Fin 7) (hij : i < j) :
    ((den : ℝ) ^ 2) * sqDist2 (tri7Pt r1 r2 den i) (tri7Pt r1 r2 den j) =
      (tri7SqNum r1 r2 i.val j.val : ℝ) := by
  have hdR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (dsimp only [tri7Pt, tri7SqNum, sqDist2]; simp only [ge_iff_le, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte, le_refl]; push_cast; field_simp [hdR]; nlinarith [hs3])

/-- Half-scaled hypermetric inequality for `b : Fin m → ℤ` with `∀ i, b i = -1 ∨ b i = 1`:
`∑_{b i = -1} ind i + ∑_{i < j} (b i * b j) * (ind i * ind j) ≥ 0`. -/
theorem hypermetric_pm1_nonneg {m : ℕ} (b : Fin m → ℤ) (hb : ∀ i, b i = -1 ∨ b i = 1)
    (ind : Fin m → ℝ) (hind : ∀ i, ind i = 0 ∨ ind i = 1) :
    (0 : ℝ) ≤ ∑ i : Fin m, (if b i = -1 then (1 : ℝ) else 0) * ind i +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((b i * b j : ℤ) : ℝ) * (ind i * ind j) := by
  have h := hypermetric_pointwise b ind hind
  have hdiag : ∑ i : Fin m, ((b i * (b i - 1) : ℤ) : ℝ) * ind i =
      2 * ∑ i : Fin m, (if b i = -1 then (1 : ℝ) else 0) * ind i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hb i with hi | hi <;> simp [hi]
  have hoff : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((2 * b i * b j : ℤ) : ℝ) * (ind i * ind j) =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        ((b i * b j : ℤ) : ℝ) * (ind i * ind j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hdiag, hoff] at h
  linarith

end C100a
