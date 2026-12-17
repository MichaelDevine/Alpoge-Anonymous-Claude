import Proofs.Polynomial.PolyMatrixDet72
import Proofs.Matrix.MatrixDetTrace42

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_4230.C

theorem aux_sym_205 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_7098 : aux_sym_9078.aux_sym_9301) (aux_sym_4813 : aux_sym_9078.aux_sym_7618) : auxDef_6581 := aux_decl_542 aux_sym_3555 aux_sym_1247 aux_sym_7098 aux_sym_4813

theorem aux_sym_7138 : AuxNs3054 := fun ℓ _ D g a => by
  obtain ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, h5, aux_sym_10106⟩ := norm_le_lem_206 ℓ D.mem g a.1 a.2
  exact ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, fun i k => (h5 i k).trans_eq (by simp), fun i k => (aux_sym_10106 i k).trans_eq (by simp)⟩

end aux_sym_6671.aux_sym_4230.C
