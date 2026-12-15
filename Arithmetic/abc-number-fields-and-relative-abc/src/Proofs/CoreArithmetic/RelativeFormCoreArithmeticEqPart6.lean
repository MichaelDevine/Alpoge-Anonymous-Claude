import Proofs.CoreArithmetic.RelativeFormCoreArithmeticStruct30Part2
import Proofs.CoreArithmetic.RelativeFormCoreArithmetic1598Part2
import Proofs.CoreArithmetic.RelativeFormCoreArithmeticLePart5
import Proofs.PolynomialRings.RelativeFormWittSubspaceLePart2
import Proofs.PolynomialRings.RelativeFormCoreArithmeticModelPart2
import Proofs.WittSubspace.CoreArithmeticNs2976CoreArithmeticEq
import Proofs.WittSubspace.RelativeFormWittSubspaceLe
import Proofs.WittSubspace.RelativeFormWittSubspaceLePart5
import Proofs.WittSubspace.RelativeFormWittSubspaceEqPart4
import Proofs.CombinatoricsGraph.RelativeFormCoreArithmetic3798
import Proofs.MatrixLinear.RelativeFormMatrixLinear1324Part2
import Proofs.WittSubspace.RelativeFormIdealIffFinPart3
import Proofs.AbelianHeights.RelativeFormMvpolyPolyMatrix
import Proofs.AbelianHeights.RelativeFormMvpolyPolySuppPart2
import Proofs.CombinatoricsGraph.RelativeFormWittSubspaceMvpoly
import Proofs.AbelianHeights.RelativeFormBij22Part2
import Proofs.PolynomialRings.RelativeFormMatrixLinearEqPart3
import Proofs.AbelianHeights.RelativeFormAbsLe200Part2

namespace Arithmetic2.RelativeForm

theorem core_arithmetic_eq_lem_54 : (∀ r n, RelativeAt r n (polynomialRingsDef_342 r n) (polynomialRingsDef_644 r n)) ∧ IsCoreArithmeticEqPred368 :=
  core_arithmetic_prop_lem_3670
    ⟨core_arithmetic_eq_lem_332, core_arithmetic_eq_lem_5460, polynomial_rings_eq_lem_180, polynomial_rings_le_lem_304, polynomial_rings_eq_lem_1400, CoreArithmeticNs2976.core_arithmetic_eq_lem_22750,
        abs_le_lem_2054,
      witt_subspace_eq_lem_1936⟩
    ⟨witt_subspace_eq_lem_3242, core_arithmetic_eq_lem_6396, abelian_heights_eq_lem_2256, tot_deg_le_lem_8⟩
    ⟨core_arithmetic_eq_lem_22948, combinatorics_graph_eq_lem_3344, polynomial_rings_eq_lem_2130, matrix_linear_eq_lem_13198, witt_subspace_eq_lem_36, ideal_lt_lem_6,
        witt_subspace_ne_zero_lem_284,
      CoreArithmeticNs2976.core_arithmetic_eq_lem_5542, CoreArithmeticNs2976.witt_subspace_prop_lem_782, polynomial_rings_eq_lem_986⟩
    ⟨cardDef_86, polynomial_rings_exists_lem_460, abelian_heights_eq_lem_1068, abelian_heights_eq_lem_380, polynomial_rings_le_lem_1664, matrix_linear_eq_lem_10878,
        combinatorics_graph_eq_lem_2064, core_arithmetic_eq_lem_12180,
      abelian_heights_le_lem_782, core_arithmetic_eq_lem_3342, core_arithmetic_eq_lem_12584⟩

theorem core_arithmetic_eq_lem_7888 : IsCoreArithmeticEqPred368 := core_arithmetic_eq_lem_54.2

end Arithmetic2.RelativeForm
