import Proofs.Matrix.MatrixDetTrace55

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_6445.aux_sym_8426
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix aux_sym_6671.L aux_sym_6671.aux_sym_6529.aux_sym_6270
variable {H D : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem aux_eq_lem_124 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x : aux_sym_3583 H.n ℝ) : ad D.L ℝ (aux_sym_4062 φ *ᵥ x) * aux_sym_4062 φ = aux_sym_4062 φ * ad H.L ℝ x := by
  induction (aux_lem_29828 : x ∈ _) using Submodule.span_induction with
  | mem x b =>
    obtain ⟨x, -, rfl⟩ := b
    rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← a, aux_eq_lem_15563]
  | zero => simp [aux_eq_zero_lem_1359]
  | add x z _ _ a b => rw [mulVec_add, aux_sym_5935, aux_sym_5935, aux_eq_lem_3490 a b]
  | smul c x _ a => rw [mulVec_smul, aux_sym_8511, aux_sym_8511, aux_eq_lem_2081 c a]
end aux_sym_4729.aux_sym_6445.aux_sym_8426
