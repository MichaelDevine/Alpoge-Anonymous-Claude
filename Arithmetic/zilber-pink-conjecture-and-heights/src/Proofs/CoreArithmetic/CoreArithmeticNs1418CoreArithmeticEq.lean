import Proofs.CoreArithmetic.JCoreArithmeticIff
import Proofs.MatrixLinear.CoreArithmeticNs1418Mono
import Proofs.PolynomialRings.GAbsLe1170
import Proofs.MatrixLinear.CoreArithmeticNs1418AbsLe2070
import Proofs.CoreArithmetic.PMatrix724
import Proofs.ComplexAnalytic.PAnalyticDerivEq
import Proofs.CombinatoricsGraph.EMatrixLinearNs1262
import Proofs.CoreArithmetic.ECoreArithmeticLePart2
import Proofs.CoreArithmetic.PCoreArithmeticEqPart4
import Proofs.ComplexAnalytic.MatrixLinearNs1976ComplexAnalyticEq
import Proofs.CoreArithmetic.QCoreArithmeticEq
import Proofs.PolynomialRings.QPolynomialRingsEq
import Proofs.CoreArithmetic.CCoreArithmeticEqPart3

set_option autoImplicit false
namespace CoreArithmeticNs1418
open MatrixLinearNs2372 CoreArithmeticNs2720

theorem core_arithmetic_eq_lem_2178 : IsAbelianHeightsLtPred4 :=
  G.polynomial_rings_prop_lem_1122 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_4004 ⟨⟩) (core_arithmetic_eq_lem_1724 ⟨⟩) (core_arithmetic_eq_lem_9672 ⟨⟩) (core_arithmetic_eq_lem_10824 ⟨⟩) (core_arithmetic_eq_lem_20032 ⟨⟩)
    (core_arithmetic_eq_lem_15466 ⟨⟩)

theorem IsCombinatoricsGraphLtPred14 : J.CoreArithmeticNs706 :=
  ⟨top J.core_arithmetic_iff_lem_596, core_arithmetic_eq_lem_2178, P.core_arithmetic_eq_lem_4722 J.core_arithmetic_iff_lem_726 (E.combinatorics_graph_eq_lem_6196 J.core_arithmetic_iff_lem_726) E.core_arithmetic_eq_lem_2096, P.core_arithmetic_eq_lem_10736, MatrixLinearNs1976.abs_eq_lem_1450, P.complex_analytic_eq_lem_184, C.core_arithmetic_eq_lem_5578, card_eq_lem_134,
    Q.core_arithmetic_eq_lem_19558, Q.polynomial_rings_exists_lem_660 (core_arithmetic_eq_lem_7694 ⟨⟩) (core_arithmetic_eq_lem_6464 ⟨⟩) (core_arithmetic_eq_lem_22122 ⟨⟩) (core_arithmetic_eq_lem_16588 ⟨⟩) (core_arithmetic_eq_lem_3366 ⟨⟩) (core_arithmetic_eq_lem_2060 ⟨⟩)
      (core_arithmetic_eq_lem_15466 ⟨⟩)⟩

theorem core_arithmetic_eq_lem_226 : PolynomialRingsNs966 := J.core_arithmetic_eq_lem_15276 IsCombinatoricsGraphLtPred14

end CoreArithmeticNs1418
