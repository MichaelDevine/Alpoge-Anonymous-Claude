import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open Matrix

private theorem core_arithmetic_eq_of_matrix_lem_406 {m N s : ℕ} (e₀ : Matrix (Fin m) (Fin m) ℚ) (U : Matrix (Fin m) (Fin N) ℚ)
    (I : Fin s → Fin m) (i : Fin s) : (e₀.submatrix I id * U) i = (e₀ * U) (I i) :=
  rfl

theorem core_arithmetic_eq_lem_2922 : IsMatrixLogExpExistsPred := by
  intro h_sum_hyp_356 F _ _ 𝒢 ι m N n M Λ ξ f u y U e₀ hM h_step_hyp_15116 hy h_step_hyp_25044 h_step_hyp_6368 s I
  exact h_sum_hyp_356 F 𝒢 ι (Fin N) (Fin m) n M s Λ ξ f u y U (e₀.submatrix I id) hM h_step_hyp_15116 hy h_step_hyp_25044
    (fun w i => by rw [core_arithmetic_eq_of_matrix_lem_406]; exact h_step_hyp_6368 w (I i))

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
