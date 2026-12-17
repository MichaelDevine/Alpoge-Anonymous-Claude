import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyComplexFinsetIff

set_option autoImplicit false
namespace aux_sym_7646.E
open aux_sym_4970.MvpolyComplexNs9 aux_sym_5369

theorem aux_lem_8260 : LogStruct8 → mvpolyComplexCoeffDef_10 := fun o =>
  ⟨fun _ _ _ _ t => ⟨fun _ h => complex_mem_lem_64 o.toAuxStruct41 t h, fun _ _ _ aux_sym_5944 h hb =>
      ⟨aux_sym_56 o.toAuxStruct41 t aux_sym_5944 h, aux_sym_5420 o.toAuxStruct41 (aux_decl_671 o.toAuxStruct41 t h hb) (aux_sym_56 o.toAuxStruct41 t aux_sym_5944 h), hom o.toAuxStruct41 t h hb, aux_sym_1389 o.toAuxStruct41 t h⟩⟩,
    fun _ _ _ _ t _ _ hN hH _ _ _ aux_sym_5944 hb hf => aux_sym_4150 o.toAuxStruct41 (aux_sym_7006 o.toAuxStruct41 hN) t hb hH aux_sym_5944 hf,
    fun _ _ _ _ t _ _ _ hN hb h => aux_sym_10624 o.toAuxStruct41 (aux_sym_7006 o.toAuxStruct41 hN) t hb h⟩

end aux_sym_7646.E
