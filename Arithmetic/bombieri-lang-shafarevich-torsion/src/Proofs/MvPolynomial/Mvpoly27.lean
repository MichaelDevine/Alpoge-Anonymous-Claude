import Proofs.IntermediateField.IntermediateFieldMvpolyPoly5
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace aux_sym_7646.W

theorem AuxNs780 : AuxStruct3 → aux_sym_4033.aux_sym_7037.computableDef_20 → AuxNs263 := by
  intro o _ N n A _ I
  refine ⟨fun d a b h => ⟨⟨h.integral, ?_⟩, aux_sym_5737.hom h.cut, fun D hD => ⟨aux_sym_5737.up hD h.cut, h.integral, h.canonical⟩⟩,
    fun h => ⟨fun g => ⟨fun k _ φ => aux_sym_5737.ideal_iff_of_ring_hom_lem_3 o.subst o.move g φ (h.integral k φ), ?_⟩, fun B _ ψ => ⟨fun k _ φ => ?_, ?_⟩,
      fun _ => ?_⟩⟩
  · obtain ⟨e, γ, h1⟩ := h.canonical
    exact aux_sym_5737.exists_of_ring_hom_eval_lem h1
  · obtain ⟨e, γ, h1, -⟩ := (o.fld_939 N n 0 0 A I g).1 0 _ (aux_sym_5737.of_ring_hom_eval_lem_2 h.smooth)
    exact aux_sym_5737.exists_of_ring_hom_eval_lem h1
  · rw [aux_sym_5737.aux_decl_370]
    exact h.integral k _
  · exact aux_sym_5737.exists_of_ring_hom_eval_lem (AuxNs76.of_ideal_ring_hom_lem_18 ψ I _ (aux_sym_5737.of_ring_hom_eval_lem_2 h.smooth))
  · obtain ⟨L, _, ψ, x, hx⟩ := aux_sym_5737.aux_sym_296 (I := I) fun k _ φ => (h.integral k φ).imp fun P hP => ⟨hP.1, hP.2.1⟩
    obtain ⟨w, hw, -⟩ := h.smooth L ψ x hx.1 hx.2
    exact aux_sym_5737.le hw

end aux_sym_7646.W
