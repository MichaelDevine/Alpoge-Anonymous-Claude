import Proofs.Matrix.MatrixDetSubmodule37

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_6529
open W (auxDef_194 aux_sym_8415)
def detDef_14 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : AuxStruct54) p (N : ℕ), D.n ≤ n → auxDef_194 D → auxDef_194 D' → aux_sym_8415 D' D p N N → |(aux_sym_9261 D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.aux_sym_5807 (M * q), ∃ γ ∈ D.aux_sym_5807 (3 * M), aux_sym_10278.aux_sym_3395 γ * p = p * aux_sym_10278.aux_sym_3395 γ'
end aux_sym_6671.aux_sym_6529
