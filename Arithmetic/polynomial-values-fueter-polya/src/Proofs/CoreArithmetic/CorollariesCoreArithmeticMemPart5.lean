module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem core_arithmetic_mem_lem_484 (g : SL(2, ℤ)) (τ : ℍ) : discrMatrixDef (g • τ) = discrMatrixDef τ := by
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hE : ModularForm.E₄ (g • τ) = denom g τ ^ (4 : ℤ) * ModularForm.E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hg τ
  have hΔ : ModularForm.discriminant (g • τ) = denom g τ ^ (12 : ℤ) * ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hg τ
  have hd : denom g τ ≠ 0 := denom_ne_zero g τ
  have h0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  simp only [discrMatrixDef, hE, hΔ]
  field_simp

end Corollaries
