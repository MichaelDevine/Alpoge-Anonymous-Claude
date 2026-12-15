import Proofs.CoreArithmetic.AbcStatementSharpInequalityAllPart2
import Proofs.CoreArithmetic.RelativeFormRelativeAtPart2

namespace Arithmetic2.RelativeForm
open NumberField

theorem core_arithmetic_eq_lem_4996 (h : IsCoreArithmeticEqPred368) : AbcStatement.SharpInequalityAllDegrees :=
  fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat, AbcStatement.tower] using this

end Arithmetic2.RelativeForm
