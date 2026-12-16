module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup

/-!
# Palomar Challenge: Upper Bound on Planar Sets Avoiding a Unit Equilateral Triangle (`C_100a`)

Formalization of `teorth/optimizationproblems` constant `C_100a`:
the supremum planar upper Banach density of a measurable subset of `ℝ²`
containing no three points forming a unit-side-length equilateral triangle.

Certifies `C_100a ≤ 546519445 / 1000000000 = 0.546519445`.
-/

@[expose] public section

open MeasureTheory Filter

namespace C100a

/-- A planar subset avoids unit equilateral triangles if no three of its points
are pairwise at Euclidean distance `1`. -/
def AvoidsUnitEquilateralTriangle (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, dist p q = 1 → dist q r = 1 → dist p r ≠ 1

/-- Axis-aligned closed square `u + [0, L]²` in `ℝ²` (`constants/100a.md`). -/
def squareAt (u : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | u 0 ≤ p 0 ∧ p 0 ≤ u 0 + L ∧ u 1 ≤ p 1 ∧ p 1 ≤ u 1 + L}

/-- Lebesgue density of `A` inside the axis-aligned square `u + [0, L]²`. -/
noncomputable def squareDensity (A : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : ℝ :=
  (volume (A ∩ squareAt u L)).toReal / (volume (squareAt u L)).toReal

/-- Planar upper Banach density of `A` over axis-aligned squares `u + [0, L]²`
(`teorth/optimizationproblems` `constants/100a.md`). -/
noncomputable def squareUpperBanachDensity (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Filter.limsup (fun L : ℝ => sSup (Set.range (fun u => squareDensity A u L))) Filter.atTop

/-- Supremum square upper Banach density of measurable planar sets avoiding unit
equilateral triangles (`teorth/optimizationproblems` constant `C_100a`). -/
noncomputable def C_100a_square : ℝ :=
  sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    MeasurableSet A ∧ AvoidsUnitEquilateralTriangle A ∧ d = squareUpperBanachDensity A}

/-- Lebesgue density of `A` inside the open Euclidean ball `B(x, R)`. -/
noncomputable def ballDensity (A : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : ℝ :=
  (volume (A ∩ Metric.ball x R)).toReal / (volume (Metric.ball x R)).toReal

/-- Planar upper Lebesgue density of `A` centered at the origin. -/
noncomputable def upperDensity (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Filter.limsup (fun R : ℝ => ballDensity A 0 R) Filter.atTop

/-- Planar upper Banach density of `A` (uniform over all ball centers). -/
noncomputable def upperBanachDensity (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Filter.limsup (fun R : ℝ => sSup (Set.range (fun x => ballDensity A x R))) Filter.atTop

/-- Supremum ball upper Banach density of measurable planar sets avoiding unit equilateral triangles. -/
noncomputable def C_100a : ℝ :=
  sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    MeasurableSet A ∧ AvoidsUnitEquilateralTriangle A ∧ d = upperBanachDensity A}

/-- Principal statement: every measurable planar set avoiding unit equilateral triangles has
square upper Banach density (`u + [0, L]²`, `constants/100a.md`), ball upper Banach density,
and upper Lebesgue density at most `546519445 / 1000000000`, and hence
`C_100a_square ≤ 546519445 / 1000000000` and `C_100a ≤ 546519445 / 1000000000`. -/
abbrev TargetStatement : Prop :=
  (∀ A : Set (EuclideanSpace ℝ (Fin 2)),
    MeasurableSet A → AvoidsUnitEquilateralTriangle A →
      squareUpperBanachDensity A ≤ (546519445 : ℝ) / (1000000000 : ℝ)) ∧
  C_100a_square ≤ (546519445 : ℝ) / (1000000000 : ℝ) ∧
  (∀ A : Set (EuclideanSpace ℝ (Fin 2)),
    MeasurableSet A → AvoidsUnitEquilateralTriangle A →
      upperBanachDensity A ≤ (546519445 : ℝ) / (1000000000 : ℝ)) ∧
  (∀ A : Set (EuclideanSpace ℝ (Fin 2)),
    MeasurableSet A → AvoidsUnitEquilateralTriangle A →
      upperDensity A ≤ (546519445 : ℝ) / (1000000000 : ℝ)) ∧
  C_100a ≤ (546519445 : ℝ) / (1000000000 : ℝ)

/-- Advertised theorem for Palomar Comparator verification. -/
theorem c100a_upper_bound : TargetStatement := by
  sorry

end C100a
