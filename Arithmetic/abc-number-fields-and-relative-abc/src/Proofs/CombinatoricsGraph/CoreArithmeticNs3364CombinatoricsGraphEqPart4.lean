import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3364MatrixLinearExists

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem combinatorics_graph_eq_lem_3830 {Γ : Type} (g h : SchemesCurvesNs400) (X : towerBound → Γ) : convex_measure_eq_lem_1760 (g * h * g⁻¹) (convex_measure_eq_lem_1760 g X) =
    convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

end Arithmetic2.E.CoreArithmeticNs3364
