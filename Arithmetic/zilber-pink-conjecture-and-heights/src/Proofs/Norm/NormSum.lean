import Proofs.Matrix.MatrixComplexFilter16
import Proofs.Matrix.MatrixSubgroupComplex13
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open aux_sym_6671.aux_sym_10665 (aux_decl_156)

theorem aux_sym_199 (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : auxDef_11439 := fun D => by
  obtain ⟨c, u, aux_sym_6786, h⟩ := (aux_sym_10665.P.aux_sym_373 (M := 3) ⟨cn, L.aux_lem_6194, L.aux_lem_11768, L.aux_lem_25823, aux_sym_1771, L.aux_lem_8125⟩ (aux_sym_10665.P.aux_sym_4150 (D := D))).sum
  obtain ⟨C, c', hC, -⟩ := (cn D).2.2.2.2
  refine ⟨c, fun γ => (1 + C) ^ c * u γ, aux_sym_6786.mul_left _, fun y hy γ => ?_⟩
  obtain ⟨a, b, d, -, e⟩ := hC _ (aux_sym_298.aux_sym_9507.aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 γ.2) hy)
  have C0 : 0 ≤ 1 + C := add_nonneg zero_le_one ((norm_nonneg _).trans e)
  have k : aux_decl_156 D (aux_sym_47 γ.1 y) ≤ (1 + ‖y‖) * ((1 + C) * ((1 + ‖y‖) * (1 + ‖aux_sym_47 γ.1 y‖))⁻¹) := by
    rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  refine (pow_le_pow_left₀ a.le k c).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h γ y hy) (pow_nonneg C0 _)) (by positivity)

end aux_sym_6671.Z.aux_sym_4567
