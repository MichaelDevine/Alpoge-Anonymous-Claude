import Proofs.NumberField.NumberFieldMatrixTrace12
import Proofs.Matrix.MatrixDetComplexEq21
import Proofs.Finset.FinsetSum3
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open aux_sym_9078
theorem aux_lem_8084 : auxDef_4536 := fun g R₀ hR hg => by
  have := N.aux_lt_lem_743 g
  refine ⟨1 / N.aux_sym_27 g, ?_, by positivity, fun τ h => (N.aux_exists_lem_373 τ h).imp fun _ => N.aux_lem_11488⟩
  rw [one_div, inv_inv]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans (aux_sym_3620.G.aux_lem_17724 hR hg)
end aux_sym_2832.aux_sym_6662
