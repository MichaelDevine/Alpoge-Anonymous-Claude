module
public import Proofs.WittSubspace.Subspace2WittSubspace726
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem core_arithmetic_ne_zero_lem_540 : WittSubspaceStruct302 := by
  intro K _ _ a x h
  have ha : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hx : x 0 = (a 0)⁻¹ := eq_inv_of_mul_eq_one_right h
  have ex : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have matrix_linear_eq_lem_13958 : a = ![a 0] := by
    funext i
    fin_cases i
    rfl
  have h2 := (witt_subspace_eq_lem_386 K).2.1 (a 0) (-1) ha
  rw [zpow_neg_one, ← hx] at h2
  rw [ex, matrix_linear_eq_lem_13958, h2]
  simp

end Arithmetic2.Roth.Subspace2
