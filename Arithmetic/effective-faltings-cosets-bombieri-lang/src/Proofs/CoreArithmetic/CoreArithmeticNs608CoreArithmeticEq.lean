import Proofs.CoreArithmetic.ExplicitConstantsFormIntegerConstant
import Proofs.CoreArithmetic.CoreArithmeticNs3664AbsLe1798
import Proofs.CoreArithmetic.CoreArithmeticNs3664CoreArithmeticLt
import Proofs.CoreArithmetic.CoreArithmeticNs3664AbsLe2002
import Proofs.CoreArithmetic.CoreArithmeticNs3664AbsLe1338

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs608

open AbcStatement Corollaries.CoreArithmeticNs3664

theorem core_arithmetic_eq_lem_8264 {K : ℕ → ℕ} (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : IsCoreArithmeticEqPred1924 K :=
  core_arithmetic_prop_lem_1516 core_arithmetic_lt_lem_502 core_arithmetic_lt_lem_508 core_arithmetic_ne_zero_lem_220 hK

theorem core_arithmetic_eq_lem_15966 : IsCoreArithmeticEqPred1924 ExplicitConstantsForm.integerConstant :=
  core_arithmetic_eq_lem_8264 ExplicitConstantsForm.core_arithmetic_eq_lem_4678

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs608
