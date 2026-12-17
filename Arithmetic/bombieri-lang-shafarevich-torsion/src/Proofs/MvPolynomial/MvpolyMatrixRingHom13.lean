import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly5
import Proofs.Derivation.DerivationMvpolyMatrixEq13
set_option autoImplicit false

namespace aux_sym_4033
open MvPolynomial
theorem aux_lem_13962 : derivationMvpolyMatrixDef_4 := fun _ A _ F =>
  ⟨aux_sym_10.aux_sym_62 F, fun g h => aux_sym_10.mul g h F, fun g _ => aux_sym_10.hom g F, fun a g _ => aux_sym_10.aux_decl_721 g F a, aux_sym_10.aux_sym_4101 F,
    fun _ _ f => ⟨fun g => aux_sym_10.aux_decl_78 g F f, fun Y => aux_sym_10.aux_sym_8351 Y F f, fun I => Matrix.ext fun q r => aux_sym_10.aux_sym_8035 F f r.1 r.2 (I q), aux_sym_10.eq_of_mvpoly_ring_hom_lem_56 F f, aux_sym_10.aux_sym_10639 F f⟩,
    fun Y I q => aux_sym_10.co Y F (I q), fun g x j => aux_sym_10.mvpoly_matrix_eq_of_ring_hom_lem_3 g F (RingHom.id A) x j, fun S g => aux_sym_10.aux_sym_60 g F S,
    fun _ _ _ D => ⟨aux_sym_10.aux_sym_7769 F D, fun _ H α o => H fun z => o ((aux_sym_10.aux_sym_7769 F D α).trans (by rw [z, map_zero])), fun g => aux_sym_10.aux_sym_1508 g F D fun p => aux_sym_10.aux_sym_7769 p D,
      fun g => (aux_sym_10.aux_sym_1508 g.val F D (Δ := aux_decl_520 D) fun p => aux_sym_10.aux_sym_7769 p D).trans (congrArg _ (by
        rw [aux_sym_47, aux_sym_10.ac, Units.mul_inv_cancel_left]
        rfl))⟩⟩
end aux_sym_4033
