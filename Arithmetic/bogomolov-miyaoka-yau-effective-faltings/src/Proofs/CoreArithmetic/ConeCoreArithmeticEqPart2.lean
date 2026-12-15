import Proofs.CoreArithmetic.ConeCoreArithmetic132
import Proofs.CoreArithmetic.ConeCoreArithmetic2590
import Proofs.CoreArithmetic.PolynomialRingsNs966CoreArithmetic2590
import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEqPart24
import Proofs.CoreArithmetic.EffectiveFormComputableEq994

namespace Arithmetic2.MilnorWood.Cone
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848

theorem core_arithmetic_eq_lem_1078 : (jump^[20] fun b => ack (4 * b + 21) (b + 5)) = jump^[10] coreArithmeticDef_2614 := by
  rw [coreArithmeticDef_2614, ← Function.iterate_add_apply]

theorem computable_eq_lem_412 : CoreArithmeticNs3170 (jump^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  rw [core_arithmetic_eq_lem_1078]
  exact core_arithmetic_eq_lem_10502.1.abs_le_lem_2052 10

theorem computable_eq_lem_190 : Computable (jump^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact linear_recurrence_eq_lem_118 _ ih
  rw [core_arithmetic_eq_lem_1078]
  exact all _ core_arithmetic_eq_lem_10502.2.1 10

theorem core_arithmetic_eq_lem_23162 : CoreArithmeticNs3494 (jump^[20] fun b => ack (4 * b + 21) (b + 5)) IsArtinGaloisEqPred2244 := by
  rw [core_arithmetic_eq_lem_1078]
  exact core_arithmetic_prop_lem_2514 PolynomialRingsNs966.core_arithmetic_prop_lem_2590 core_arithmetic_prop_lem_2590 core_arithmetic_eq_lem_10502.1 (fun _ => le_rfl)
    (core_arithmetic_eq_lem_10502.2.2 _ fun _ => le_rfl).all.1

end Arithmetic2.MilnorWood.Cone
