import Proofs.MatrixLinear.AMatrixLinearLePart2

namespace Arithmetic2.A
open Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_exists_lem_996 : IsMatrixLinearLePred134 := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : polynomial_rings_eq_lem_3802 d r s l m κ = 100 * (Q * X) := by rw [polynomial_rings_eq_lem_3802, hX, hQ]; ring
  have hK : matrixLinearDef_1506 r s l m = 36 * (r ^ 4 * (MatrixLinearNs1090 m * (l + s))) := by rw [matrixLinearDef_1506]; ring
  have hG : κ + 1 ≤ SchemesCurvesNs400 d κ (d + 1) := by
    rw [SchemesCurvesNs400]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : SchemesCurvesNs400 d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have norm_le_lem_480 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_12202 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_hyp_51052 : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have h_le_hyp_3318 : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have h_le_hyp_896 : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : MatrixLinearNs1090 m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have h_step_hyp_35326 : r ^ 4 * (MatrixLinearNs1090 m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ h_step_hyp_51052)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Arithmetic2.A
