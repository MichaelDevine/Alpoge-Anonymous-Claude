import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart8

namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville

def IsPrimeLePred46 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

end Arithmetic2.E.CoreArithmeticNs2322
