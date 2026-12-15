module
public import Proofs.CoreArithmetic.CompleteVarietiesLinearRecurrence166
public import Proofs.CoreArithmetic.AbcStatementTower

@[expose] public section

namespace Arithmetic2.V.SharpForm
open Arithmetic2.CompleteVarieties

def fiveExponentials (b : ℕ) : ℕ := AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5)

def IsCoreArithmeticEqPred2234 : Prop := IsCoreArithmeticEqPred1300 fiveExponentials ∧ IsCoreArithmeticLePred46 fiveExponentials

end Arithmetic2.V.SharpForm
