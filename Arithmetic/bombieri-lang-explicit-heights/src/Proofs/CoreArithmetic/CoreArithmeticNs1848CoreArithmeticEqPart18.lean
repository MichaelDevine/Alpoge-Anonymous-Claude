import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEqPart2

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.E Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

theorem core_arithmetic_eq_lem_16578 : IsCoreArithmeticLePred498 := by
  intro b
  have h := (abs_le_lem_224 combinatorics_graph_le_lem_394 8 b).trans (abs_le_lem_322 12 5 b)
  rw [coreArithmeticDef_2840, Nat.add_comm b 5]
  exact h

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
