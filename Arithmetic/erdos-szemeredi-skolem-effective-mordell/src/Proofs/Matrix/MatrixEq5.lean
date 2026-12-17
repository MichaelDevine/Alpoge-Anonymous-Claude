import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open Matrix

private theorem eq_of_matrix_lem_405 {m N s : ℕ} (e₀ : Matrix (Fin m) (Fin m) ℚ) (U : Matrix (Fin m) (Fin N) ℚ)
    (I : Fin s → Fin m) (i : Fin s) : (e₀.submatrix I id * U) i = (e₀ * U) (I i) :=
  rfl

theorem aux_lem_3879 : numberFieldDerivationMatrixDef_3 := by
  intro h_step_54536 F _ _ 𝒢 ι m N n M Λ ξ f u y U e₀ hM h_step_13349 hy h_step_22177 h_step_5568 s I
  exact h_step_54536 F 𝒢 ι (Fin N) (Fin m) n M s Λ ξ f u y U (e₀.submatrix I id) hM h_step_13349 hy h_step_22177
    (fun w i => by rw [eq_of_matrix_lem_405]; exact h_step_5568 w (I i))

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
