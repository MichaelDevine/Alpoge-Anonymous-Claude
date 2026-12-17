import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixDetLe13

set_option autoImplicit false

namespace aux_sym_7646.E
open aux_sym_4970.MvpolyComplexNs9 aux_sym_4354

theorem aux_lem_23345 : LogStruct8 → mvpolyMatrixDetDef_26 := fun f =>
  have K := f.toAuxStruct41
  ⟨fun _ _ _ _ v => ⟨fun _ => aux_sym_4611 K, fun _ => aux_sym_5202 K,
    fun _ _ a b => ⟨aux_sym_6683 K a b, aux_lem_5593 K a b, aux_lem_33098 K a b, fun _ => aux_lem_16695 K a, fun _ => aux_sym_1783 K v a⟩, fun _ _ => det_lem_58 K v f.more,
    fun _ _ _ _ t h => ⟨sum_lem_202 K v t h, prod_lem K v t h, fun _ => aeval_of_mvpoly_complex_lem_3 K v t h, fun _ _ _ => aux_lem_3036 K v t h⟩⟩,
  fun _ _ _ _ t _ G n h => ⟨aux_sym_2079 K (aux_sym_7006 K n) t h, fun c hc =>
    aux_lem_3036 K (G' := fun a (u : (Fin (c a) → _) × (Fin (c a) → _)) => aux_sym_14 (G a) u.1 u.2) (aux_sym_7006 K n) t h (mvpoly_matrix_lem_13 K (aux_sym_7006 K n) h f.more hc)⟩⟩

end aux_sym_7646.E
