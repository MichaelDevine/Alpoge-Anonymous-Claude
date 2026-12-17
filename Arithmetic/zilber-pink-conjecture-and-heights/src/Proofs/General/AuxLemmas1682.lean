import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe29
import Proofs.MvPolynomial.MvpolyPolyRingHom85
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero18
import Proofs.MvPolynomial.MvpolyPolyIdealNeZero12
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe24
import Proofs.MvPolynomial.MvpolyPolyRingHom87
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly141
import Proofs.Valuation.ValuationMvpolyPolyLe15

set_option autoImplicit false
namespace aux_sym_4729.AuxNs2420
open aux_sym_6671 aux_sym_6671.H

theorem aux_decl_202 (q : mvpolyFinsetOptionDef_7) (h : mvpolyOptionAevalDef_5) : auxDef_595 := AuxNs991.aux_lem_16592 aux_sym_10896 aux_sym_2804 aux_sym_10411 AuxStruct4.aux_lem_6281 q h
theorem aux_decl_367 (s : auxDef_5028) (h : mvpolyOptionAevalDef_5) (t : auxDef_3080) (p : mvpolyPolyAlgHomDef_34) : aux_sym_672 := AuxNs5354.AuxNs5273.aux_decl_367 aux_sym_2804 s h t p aux_sym_3900.aux_sym_8147
theorem aux_sym_5615 (q : mvpolyFinsetOptionDef_7) (h : mvpolyOptionAevalDef_5) (s : auxDef_5028) (c : aux_sym_9078.aux_sym_6091.complexDef_83) (g : aux_sym_9078.aux_sym_6091.finrankDef_7) : AuxNs2056 true := U.aux_lem_28261 aux_sym_10896 AuxStruct4.aux_lem_21985 (aux_decl_202 q h) s c g
theorem aux_lem_21096 (q : mvpolyFinsetOptionDef_7) (h : mvpolyOptionAevalDef_5) (s : auxDef_5028) (t : auxDef_3080) (p : mvpolyPolyAlgHomDef_34) (b : aux_sym_9078.aux_sym_6091.auxDef_10264) (g : aux_sym_9078.aux_sym_6091.finrankDef_7) : AuxNs2056 false :=
  aux_sym_8575 aux_sym_10896 aux_sym_1110 aux_sym_2804 aux_sym_10411 mono AuxStruct4.aux_lem_21985 (aux_decl_202 q h) (aux_decl_367 s h t p) b g

end aux_sym_4729.AuxNs2420
