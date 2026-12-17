import Proofs.MvPolynomial.MvpolySubmodulePrime10

namespace aux_sym_5167.A
open aux_sym_5167.aux_sym_349

theorem aux_lem_23911 : auxDef_11839 := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : aux_sym_5822 d r s l m κ = 100 * (Q * X) := by rw [aux_sym_5822, hX, hQ]; ring
  have hK : auxDef_13374 r s l m = 36 * (r ^ 4 * (aux_sym_4230 m * (l + s))) := by rw [auxDef_13374]; ring
  have hG : κ + 1 ≤ aux_sym_4202 d κ (d + 1) := by
    rw [aux_sym_4202]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : aux_sym_4202 d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have aux_sym_4352 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h_step_43846 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_45210 : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have h_step_12133 : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have h_step_3155 : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : aux_sym_4230 m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have h_step_31141 : r ^ 4 * (aux_sym_4230 m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ h_step_45210)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end aux_sym_5167.A
