import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.Matrix.MatrixFinsetLe3
import Proofs.Matrix.MatrixTraceSubmoduleEq10

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open Matrix
open aux_sym_9078 (matrixDef_73 aux_sym_7418)

theorem aux_lem_10842 : aux_sym_8085 := fun κ _ _ R hR hκ Q B P P' Z χ ν e z w d s h0 t => by
  have aux_sym_6736 : 1 ≤ R := by unfold aux_sym_6058 at hR; omega
  have aux_sym_8586 : (0 : ℝ) < R := by exact_mod_cast aux_sym_6736
  obtain ⟨C, hC, H⟩ := aux_sym_9078.aux_lem_13601 κ (1 / R) (by positivity) R hR hκ (by rw [one_div, inv_inv])
  have e' : P' * P = 1 := mul_eq_one_comm.1 e
  have e2 : ∀ X : Matrix κ κ ℝ, P * (P' * X) = X := fun X => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have aux_sym_7858 : ∀ X : Matrix κ κ ℝ, P'ᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul]
  have u : IsUnit (Pᵀ * Q * P).det := by
    have := isUnit_det_of_right_inverse e
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (matrixDef_73 Z)ᵀ * (Pᵀ * Q * P) = Pᵀ * Q * P * matrixDef_73 Z := by
    rw [z]
    simp only [transpose_mul, Matrix.mul_assoc, e2, aux_sym_7858]
    rw [← Matrix.mul_assoc _ Q, s, Matrix.mul_assoc]
  have aux_sym_3795 : (matrixDef_73 Z * matrixDef_73 Z).trace ≤ ν := by
    rw [z]
    simp only [Matrix.mul_assoc, e2]
    rwa [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_one]
  have B' := H (Pᵀ * Q * P) χ ν {Z} w h0 (fun A h => by
      rw [Set.mem_singleton_iff.1 h, s', trace_mul_comm, Matrix.mul_assoc _ _ (matrixDef_73 Z), nonsing_inv_mul_cancel_left _ _ u]
      exact aux_sym_3795) Z rfl
    (Submodule.subset_span ⟨Z, rfl, by rw [Matrix.mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]⟩)
  have C1 : C ≤ A 1 R := hC.trans (by exact_mod_cast aux_le_lem_1494 (k := 5) aux_sym_6736 le_rfl)
  exact fun i j => (B' i j).trans (mul_le_mul_of_nonneg_right C1 h0.le)

end aux_sym_4729.aux_sym_3388
