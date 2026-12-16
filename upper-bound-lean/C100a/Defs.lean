module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup
import C100a.FixedIv


@[expose] public section

open MeasureTheory Filter

namespace C100a

def AvoidsUnitEquilateralTriangle (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, dist p q = 1 → dist q r = 1 → dist p r ≠ 1

def squareAt (u : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | u 0 ≤ p 0 ∧ p 0 ≤ u 0 + L ∧ u 1 ≤ p 1 ∧ p 1 ≤ u 1 + L}

noncomputable def squareDensity (A : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : ℝ :=
  (volume (A ∩ squareAt u L)).toReal / (volume (squareAt u L)).toReal

noncomputable def squareUpperBanachDensity (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Filter.limsup (fun L : ℝ => sSup (Set.range (fun u => squareDensity A u L))) Filter.atTop

noncomputable def C_100a_square : ℝ :=
  sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    MeasurableSet A ∧ AvoidsUnitEquilateralTriangle A ∧ d = squareUpperBanachDensity A}

noncomputable def ballDensity (A : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : ℝ :=
  (volume (A ∩ Metric.ball x R)).toReal / (volume (Metric.ball x R)).toReal

noncomputable def upperDensity (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Filter.limsup (fun R : ℝ => ballDensity A 0 R) Filter.atTop

noncomputable def upperBanachDensity (A : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Filter.limsup (fun R : ℝ => sSup (Set.range (fun x => ballDensity A x R))) Filter.atTop

noncomputable def C_100a : ℝ :=
  sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    MeasurableSet A ∧ AvoidsUnitEquilateralTriangle A ∧ d = upperBanachDensity A}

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

end C100a
