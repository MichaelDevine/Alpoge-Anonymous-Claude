import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEqPart2

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_eq_lem_7374 : IsComputableEqPred24 := by
  unfold IsComputableEqPred24
  have h : coreArithmeticDef_2840 = fun g => ack 13 (g + 5) := rfl
  rw [h]
  exact computable₂_ack.comp (Computable.const 13)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
