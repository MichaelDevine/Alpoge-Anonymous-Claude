module
public import Proofs.PolynomialRings.SharpFormCoreArithmeticNs88
import Proofs.MatrixLinear.SharpFormMatrix186
import Proofs.CombinatoricsGraph.SharpFormCombinatoricsGraphEq
import Proofs.PolynomialRings.SharpFormPolynomialRings684
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart11

namespace Arithmetic2.V.SharpForm

public theorem core_arithmetic_eq_lem_25338 : IsPolynomialRingsEqPred814 := fun hC hB hR hL hD hI h_step_hyp_34274 hW =>
  core_arithmetic_eq_lem_8412 (matrix_linear_eq_lem_3444 hC hR hL hD h_step_hyp_34274) (combinatorics_graph_eq_lem_382 hC hB hR hL hD hI hW)
    (polynomial_rings_eq_lem_6262 hC hB hR hL hD hW)

end Arithmetic2.V.SharpForm
