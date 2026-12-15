module

public import Proofs.WittSubspace.PlacedTensorLiouvillePrimeZmodPrimePart2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIndepPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem MatrixLinearNs110.convex_measure_eq_of_disjoint_lem_28 (A : MatrixLinearNs110) {k} (E E' E'' : ConvexMeasureNs2026.Data2 A.M k) (I I' : Finset CombinatoricsGraphNs16)
    (hI : Disjoint I I')
    (h : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v)
    (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).convex_measure_eq_lem_120 p = (E.h A.mass).convex_measure_eq_lem_120 p ⊞₂ (E'.h A.mass).convex_measure_eq_lem_120 p := by
  exact ConvexMeasureNs2026.add (fun S T hS hT => A.prod.mvpoly_poly_val_le_lem hI S hS T hT) E E' E'' h h' hg hz p hp
end PlacedTensorLiouville
