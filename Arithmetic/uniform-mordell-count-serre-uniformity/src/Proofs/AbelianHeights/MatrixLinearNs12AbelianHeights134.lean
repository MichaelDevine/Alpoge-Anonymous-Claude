module
public import Proofs.AbelianHeights.CorollariesMatrixLinearNs2686

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries

def abelianHeightsDef_134 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

def IsPrimeEqPred138 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → IsAbelianHeightsExistsPred46 abelianHeightsDef_134 p

def IsAbelianHeightsEqPred50 : Prop := PrimeProdZmodStruct → IsPrimeEqPred138

end Arithmetic2.Variants.MatrixLinearNs12
