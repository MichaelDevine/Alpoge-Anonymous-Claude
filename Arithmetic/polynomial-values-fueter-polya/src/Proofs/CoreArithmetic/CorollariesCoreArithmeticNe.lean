module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart43

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

theorem core_arithmetic_ne_zero_lem_26 (hF : IsAbelianHeightsExistsPred152) (τ : ℍ) : abelianHeightsDef_74 τ ≠ 0 := by
  have h : abelianHeightsDef_74 τ = abelianHeightsDef_48 (abelianHeightsDef_192 τ) := by
    simp only [abelianHeightsDef_74, abelianHeightsDef_246, abelianHeightsDef_328, abelianHeightsDef_48]
    ring
  rw [h]
  exact (abelian_heights_eq_lem_2432 hF (abelianHeightsDef_192 τ)).1

end Corollaries
