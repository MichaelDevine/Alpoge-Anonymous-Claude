module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

class ConvexMeasureNs210.IsDense {K : Type} [Field K] (W : ConvexMeasureNs210 K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 ι = Set.univ
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace MatrixLinearNs370
variable {K : Type} [Field K] (W : ConvexMeasureNs210 K) {Γ Δ : Type}

theorem convex_measure_eq_lem_360 : ∀ (g : convexMeasureDef_312) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y :=
  W.convex_measure_eq_lem_4068
instance : SMulCommClass convexMeasureDef_312 ℝ≥0 W.M.F := ⟨convex_measure_eq_lem_360 W⟩

def IsMvpolyPolyIdealEqZeroPred12 (Z : towerBound → Γ) : W.M.F := W.F (ConvexMeasureNs406.F (Setoid.ker Z))
def convexMeasureDef_424 (I : Finset CombinatoricsGraphNs16) : W.M.F := W.F (ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ I)
def WittSubspaceNs122.top (B : WittSubspaceNs122) : W.M.F := W.F (ConvexMeasureNs406.F B.polynomialRingsDef_42)
def WittSubspaceNs122.mvpoly_poly_eq_lem_14 (B : WittSubspaceNs122) : W.M.F := B.g • convexMeasureDef_424 W B.I
def IsConvexMeasureMemPred12 (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.ConvexMeasureGenNs W.IsAbsExistsPred4 Unit
def IsDisjointAbsExistsPred (I : Finset CombinatoricsGraphNs16) : Set (W.M.Sub Unit) :=
  {U | ∃ I', Disjoint I I' ∧ U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 W.F I'}
def ConvexMeasureNs1804 (I : Finset CombinatoricsGraphNs16) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop :=
  S ∈ W.M.ConvexMeasureGenNs (IsDisjointAbsExistsPred W I) ι
def ConvexMeasureNs352 (I : Finset CombinatoricsGraphNs16) (y : W.M.F) : Prop := ∀ t, ConvexMeasureNs1804 W I (y.step t)
def WittSubspaceNs122.MatrixLinearNs2764 (B : WittSubspaceNs122) (y : W.M.F) : Prop := ConvexMeasureNs352 W B.I (B.g⁻¹ • y)
def ConvexMeasureExactNs2 {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) : Prop :=
  ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.schemes_curves_eq_lem_2 ∧
  ∫ t, t ^ (2 * k) ∂x.schemes_curves_eq_lem_2 ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm_integral_eq_of_measurable_lem x ^ (2 * k)

end MatrixLinearNs370
end PlacedTensorLiouville
