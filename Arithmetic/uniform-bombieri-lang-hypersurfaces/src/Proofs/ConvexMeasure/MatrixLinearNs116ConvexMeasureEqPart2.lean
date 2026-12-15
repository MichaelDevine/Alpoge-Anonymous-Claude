import Proofs.PolynomialRings.PolynomialRingsNs478MvpolyPolyTot
import Proofs.MatrixLinear.PolynomialRingsNs478LinearMatrixLinear2050

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

open PolynomialRingsNs478 in
theorem convex_measure_eq_lem_5648 : IsPolynomialRingsEqPred1408 := by
  intro sh matrix_eq_lem_2602 de X _ C k β e σ r hC h
  exact ⟨fun f i hf => diff_on_diff_prop_lem_24 sh hC h hf i,
    fun f hf => ⟨polynomial_rings_prop_lem_56 sh hC h, polynomial_rings_prop_lem_1292 sh hC h hf⟩,
    fun φ i hφ => matrix_linear_prop_lem_1234 sh hC h hφ i, fun φ i hφ => matrix_linear_exists_lem_1006 sh hC h hφ i,
    (de X C k β e σ r hC h).1, (de X C k β e σ r hC h).2, matrix_eq_lem_2602 X C k β e σ r hC h⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
