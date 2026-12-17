import Proofs.General.AuxDefs10
import Proofs.MvPolynomial.MvpolyMatrixIdealEq5
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq21
set_option autoImplicit false

namespace aux_sym_7646.D
attribute [local irreducible] finsetSumDef_19 sumDef_192 aux_sym_6299 in
theorem aux_lem_9007 : AuxStruct216 → mvpolyEvalDef_36 → mvpolyMatrixDef_18 := by
  intro o aux_sym_4684 s N c d
  obtain ⟨t, ψ, k⟩ := AuxNs3133.elim o.aux_sym_6299 o.fld_1699 s N c d
  obtain ⟨a, e, h⟩ := aux_sym_10825.aux_sym_5466 o.aux_sym_6299 o.aux_sym_6351 o.smooth o.move o.fld_2931 s N c d
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => (h K y).1⟩, aux_sym_4684 N 1, fun K _ _ O y w g γ m => ?_⟩, fun K _ _ y => ⟨fun O => (k K O y).symm, fun γ => ((h K y).2 γ).1⟩⟩
  obtain ⟨u, hu⟩ := aux_sym_10825.aux_sym_8322 O w m.1
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_10825.aux_sym_8322 O w m.2
  exact (k K O _).1 (((h K y).2 _).2 O u v hu aux_sym_6589 ((k K O y).2 g))
end aux_sym_7646.D
