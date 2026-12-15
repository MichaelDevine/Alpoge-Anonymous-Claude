import Proofs.WittSubspace.WittSubspaceNs488Place

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs488
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

namespace IsSubadditiveTensorNorm
variable (g : IsSubadditiveTensorNorm K n)
def height_2 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) /
    finrank ℚ K
end IsSubadditiveTensorNorm

end Arithmetic2.WittSubspaceNs488
