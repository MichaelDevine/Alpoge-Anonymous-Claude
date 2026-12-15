import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart12
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_23838 : Arithmetic2.WittSubspaceWeightNs10.Core.IsCardExistsPred32 :=
  fun ι κ φ _ _ _ n s k h₁ h₂ h₃ h₄ h₅ h₆ =>
    ⟨Arithmetic2.E.constantZero k, Arithmetic2.E.constantZero k, Arithmetic2.core_arithmetic_eq_lem_1372 ι κ φ n s k h₁ h₂ h₃ h₄ h₅ h₆⟩

theorem core_arithmetic_eq_lem_11580 : IsLogHeightDiscrFinrankExistsPred26 :=
  core_arithmetic_eq_lem_7486 core_arithmetic_eq_lem_23838

end Arithmetic2.AbelianHeights
