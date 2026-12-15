import Proofs.CoreArithmetic.CoreArithmeticNs2478SumLeSupp
import Proofs.MatrixLinear.CoreArithmeticNs2478ArtinGaloisLe

namespace Arithmetic2.EffectiveForm
open CoreArithmeticNs3662 CoreArithmeticNs2478

theorem core_arithmetic_eq_lem_19840 : IsMatrixLinearEqPred1492 := fun L _ _ _ _ _ _ _ =>
  { matrix_linear_ne_zero_lem_412 := ncard_abs_ne_zero_lem_2 L
    form := core_arithmetic_le_lem_6398 L
    deriv_sum_eq_of_coeff_lem := core_arithmetic_le_lem_1338 L
    single := matrix_linear_iff_lem_108 L
    param := matrix_linear_le_lem_736 L
    mem := matrix_linear_eq_lem_720 L
    rank := finrank_eq_lem_164 L
    ext := matrix_linear_eq_lem_10384 L }

end Arithmetic2.EffectiveForm
