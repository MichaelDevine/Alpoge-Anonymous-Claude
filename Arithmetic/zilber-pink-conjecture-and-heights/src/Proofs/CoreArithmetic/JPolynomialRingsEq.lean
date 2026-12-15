import Proofs.CoreArithmetic.JCoreArithmeticEqPart15
import Proofs.MatrixLinear.KMatrixLinearExistsPart2

set_option autoImplicit false

namespace ArtinGaloisNs298.J
open MatrixLinearNs2372 CoreArithmeticNs1846

theorem polynomial_rings_eq_lem_5622 : K.IsMatrixLinearExistsPred136 := fun _ _ _ tac_step_4 _ _ hτ h0 =>
  (CoreArithmeticNs1418.Q.gen (CoreArithmeticNs2720.core_arithmetic_eq_lem_7694 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_6464 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_22122 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_16588 ⟨⟩)
    (CoreArithmeticNs2720.core_arithmetic_eq_lem_3366 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_2060 ⟨⟩) tac_step_4.polynomial_rings_prop_lem_952 tac_step_4.galois_mem_lem_4 hτ h0).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem core_arithmetic_eq_lem_14142 : IsMvpolyPolyExistsPred112 :=
  K.core_arithmetic_eq_lem_14142 core_arithmetic_le_lem_4776 CoreArithmeticNs1418.IsCombinatoricsGraphLtPred14.cut polynomial_rings_eq_lem_5622 (core_arithmetic_eq_lem_17924 ⟨⟩) (core_arithmetic_eq_lem_19010 ⟨⟩) (core_arithmetic_eq_lem_1630 ⟨⟩) (core_arithmetic_eq_lem_25396 ⟨⟩) (core_arithmetic_eq_lem_12444 ⟨⟩)
    (core_arithmetic_eq_lem_10512 ⟨⟩)

end ArtinGaloisNs298.J
