module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.CoreArithmetic.CorollariesDerivEq2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem core_arithmetic_eq_zero_lem_458 : ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
  set g : SL(2, ℤ) := ModularGroup.S * ModularGroup.T with h_step_hyp_44526
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hfix : g • UpperHalfPlane.ρ = UpperHalfPlane.ρ :=
    ModularGroup.stabilizer_ρ.mpr (by simp [h_step_hyp_44526])
  have hE : ModularForm.E₄ (g • UpperHalfPlane.ρ) =
      denom g UpperHalfPlane.ρ ^ (4 : ℤ) * ModularForm.E₄ UpperHalfPlane.ρ :=
    SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hg UpperHalfPlane.ρ
  have hd : denom g UpperHalfPlane.ρ = (UpperHalfPlane.ρ : ℂ) + 1 := by
    simp [h_step_hyp_44526, denom, ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfix, hd] at hE
  have coeff_ne_zero_of_val_lem : (UpperHalfPlane.ρ : ℂ) + 2 ≠ 0 := by
    intro h
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
    simp [UpperHalfPlane.ρ] at core_arithmetic_eq_of_has_deriv_lem
  have h2 : ((UpperHalfPlane.ρ : ℂ) + 2) * ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
    simp only [zpow_ofNat] at hE
    linear_combination hE + ModularForm.E₄ UpperHalfPlane.ρ *
      ((UpperHalfPlane.ρ : ℂ) ^ 2 + 3 * UpperHalfPlane.ρ + 2) * UpperHalfPlane.ρ_sq
  exact (mul_eq_zero.mp h2).resolve_left coeff_ne_zero_of_val_lem

private theorem core_arithmetic_eq_zero_lem_682 : ModularForm.E₆ UpperHalfPlane.I = 0 := by
  have hg : ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have hfix : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I :=
    ModularGroup.stabilizer_I.mpr (by simp)
  have hE : ModularForm.E₆ (ModularGroup.S • UpperHalfPlane.I) =
      denom ModularGroup.S UpperHalfPlane.I ^ (6 : ℤ) * ModularForm.E₆ UpperHalfPlane.I :=
    SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ hg UpperHalfPlane.I
  have hd : denom ModularGroup.S UpperHalfPlane.I = Complex.I := by
    simp [denom, ModularGroup.coe_S]
  rw [hfix, hd] at hE
  have h2 : (2 : ℂ) * ModularForm.E₆ UpperHalfPlane.I = 0 := by
    simp only [zpow_ofNat] at hE
    linear_combination hE + ModularForm.E₆ UpperHalfPlane.I *
      (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem core_arithmetic_eq_zero_lem_18 : discrMatrixDef UpperHalfPlane.ρ = 0 := by
  simp [discrMatrixDef, core_arithmetic_eq_zero_lem_458]

theorem matrix_linear_eq_lem_4524 : discrMatrixDef UpperHalfPlane.I = 1728 := by
  have h := discr_eq_lem_46 UpperHalfPlane.I
  rw [core_arithmetic_eq_zero_lem_682] at h
  simpa [sub_eq_zero] using h

end Corollaries
