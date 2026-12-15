import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452
import Proofs.ArtinGalois.CoreArithmeticNs1138CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs1138CoreArithmeticExists

namespace Arithmetic2.CoreArithmeticNs50

theorem core_arithmetic_eq_lem_14864 (_h : CoreArithmeticStruct328) : MatrixLinearNs116 := by
  intro K L _ _ _ _ _ _ W hW
  have h1 := CoreArithmeticNs1138.core_arithmetic_prop_lem_2640 W
  have h2 := CoreArithmeticNs1138.core_arithmetic_prop_lem_204 W hW
  refine ⟨h1, h2, fun V => ⟨CoreArithmeticNs1138.polynomial_rings_eq_lem_74 V, CoreArithmeticNs1138.value_2 V, CoreArithmeticNs1138.prime_iff_lem_42 V,
    fun x hx => ⟨CoreArithmeticNs1138.core_arithmetic_eq_lem_22716 V hx, CoreArithmeticNs1138.matrix_linear_dvd_of_ideal_prime_lem V hx⟩⟩, fun b => ?_, fun Q => CoreArithmeticNs1138.val_iff_lem_458 Q⟩
  have := CoreArithmeticNs1138.polynomial_rings_eq_lem_74 b.1
  exact CoreArithmeticNs1138.val_iff_lem_472 b

end Arithmetic2.CoreArithmeticNs50
