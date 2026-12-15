import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRings1622
import Proofs.MatrixLinear.MatrixLinearNs116Cont56

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

open MatrixLinearNs376 in
theorem convex_measure_eq_lem_7136 : IsPolynomialRingsEqPred1584 := by
  intro sh artin_galois_iff_lem_86 fl n X _ U hU
  obtain ⟨hQ, h_eq_hyp_6194, h_integral_hyp_50, hchar⟩ := artin_galois_iff_lem_86 n X U hU
  exact ⟨hQ, h_eq_hyp_6194, h_integral_hyp_50, hchar, fun f hf h => polynomial_rings_prop_lem_1622 fl hU hf h, polynomial_rings_eq_lem_4976, polynomial_rings_eq_lem_1314,
    fun B B' => polynomial_rings_eq_lem_5210, fun φ hφ => ⟨cont_prop_lem_56 sh hU hφ, mvpoly_poly_log_eq_lem_4 fl hU hφ⟩⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
