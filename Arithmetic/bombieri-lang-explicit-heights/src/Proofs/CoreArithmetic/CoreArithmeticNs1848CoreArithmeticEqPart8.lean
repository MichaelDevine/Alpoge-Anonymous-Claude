import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 PolynomialRingsNs14

theorem core_arithmetic_eq_lem_3006 : IsCoreArithmeticEqPred1074 := by
  intro A hA
  have h₀ : CoreArithmeticNs3170 A := hA.1
  have coeff_sum_mem_lem_80 : IsSumLePred28 A^[99 ^ 0] := (hA.2.2.1 _ fun _ => le_rfl).1.2.2.1
  have ke : CoreArithmeticNs3494 A^[99 ^ 1] IsMvpolyPolySumExistsPred12 :=
    h₀.core_arithmetic_eq_lem_22326 0 fun _ h => Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_prop_lem_884.kernel _ _ h coeff_sum_mem_lem_80
  have coreArithmeticDef_1504 : CoreArithmeticNs3494 A^[99 ^ 2] IsMvpolyPolySumLePred4 :=
    h₀.core_arithmetic_eq_lem_22326 1 fun _ h => Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.core_arithmetic_prop_lem_884.relative _ _ h (ke.at h₀ 1)
  exact coreArithmeticDef_1504.next h₀

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
