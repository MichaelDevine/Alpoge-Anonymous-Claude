module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmod6
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart19

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Real UpperHalfPlane Corollaries

private theorem core_arithmetic_le_lem_6012 {p : ℕ} (hp : abelianHeightsDef_344 ≤ p) : 100 ≤ p := by
  have h := AbelianHeightsNs522.abelian_heights_le_lem_622 hp
  have h2 : (100 : ℝ) ≤ p := le_trans (by norm_num) h
  exact_mod_cast h2

theorem core_arithmetic_eq_lem_11800 : IsCoreArithmeticEqPred1692 := by
  intro hN hW p _ c τ hp hτ
  exact ⟨hN p c τ (core_arithmetic_le_lem_6012 hp) hτ,
    fun h => hW p c τ (AbelianHeightsNs522.abelian_heights_le_lem_622 hp) hτ h⟩

end Arithmetic2.Variants.MatrixLinearNs12
