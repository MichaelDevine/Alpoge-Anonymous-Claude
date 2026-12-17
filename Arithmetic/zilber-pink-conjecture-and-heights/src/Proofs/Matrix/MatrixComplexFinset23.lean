import Proofs.Matrix.MatrixDetLinearMap29
import Proofs.Matrix.MatrixDetLinearMapLe7
import Proofs.Matrix.MatrixSubalgebraComplex3

set_option autoImplicit false
namespace AuxNs1671.AuxNs31.aux_sym_9860
open Matrix Complex

theorem aux_sym_8523 : matrixDetLinearMapDef_4 := fun _ _ => det_eq_of_linear_map_complex_lem
theorem aux_sym_9136 : auxDef_6409 := fun g M => by
  obtain ⟨C, c0, h⟩ := aux_sym_2832.aux_sym_5475.aux_sym_8961.norm_le_lem_95 g
  refine ⟨C ^ g, g, fun τ t => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_⟩
  have := h τ (1 + ∑ i, ∑ j, |aux_sym_9078.aux_sym_822 τ i j|) (fun i => (((c i : ℕ) : ℚ) / M : ℚ)) (le_add_of_nonneg_right (by positivity))
    (aux_sym_1413 t.2 (by positivity) (by
      rw [Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le zero_le_one (le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => ?_))
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)))
  rw [← mul_pow]
  simpa only [aux_sym_2832.auxDef_4665, aux_sym_9078.aux_sym_9136, aux_sym_9078.aux_sym_5344, ofReal_ratCast] using this

end AuxNs1671.AuxNs31.aux_sym_9860
