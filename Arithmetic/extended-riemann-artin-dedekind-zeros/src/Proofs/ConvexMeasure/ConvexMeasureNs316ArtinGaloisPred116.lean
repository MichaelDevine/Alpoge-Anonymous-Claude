module

public import Proofs.ConvexMeasure.ConvexMeasureNs198ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs760ConvexMeasureCoprime

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs316

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.MatrixLinearNs760 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs198

def IsArtinGaloisPropPred116 (p : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) (e : Fin 3 → ℕ) (t : Node2) : Prop :=
  IsCoprime f g ∧ 1 ≤ natDegDef_16 f g ∧
    (∀ v, e v ≠ 0 → zmodZmodDef_8 f g (linear_recurrence_le_lem p (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v))) = linear_recurrence_le_lem p (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)) ∧
      e v ≤ IsZmodExistsPred14 f g (linear_recurrence_le_lem p (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)))) ∧
    linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (t.IsSubmoduleIffPred p) = zmodZmodDef_8 f g (linear_recurrence_le_lem p (Node2.IsSubmoduleIffPred p (some 0)))

def convexMeasureDef_360 (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => min a ((k : ℝ) * μ).toNNReal

def convexMeasureDef_730 (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => a - ((k : ℝ) * μ).toNNReal

end ArtinDedekindLSeries.Filter.ConvexMeasureNs316
