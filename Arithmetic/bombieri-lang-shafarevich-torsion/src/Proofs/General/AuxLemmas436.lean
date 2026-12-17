import Proofs.General.AuxDefs10
import Proofs.MvPolynomial.MvpolyMatrixIdealEq5
set_option autoImplicit false

namespace aux_sym_7646.D
theorem aux_lem_8033 : AuxStruct94 → mvpolyEvalDef_36 → mvpolyMatrixSumDef_16 := by
  intro o aux_sym_4684 N c d q
  obtain ⟨t, ψ, a, e, h⟩ := aux_sym_10825.aux_sym_2198 o.subst o.smooth o.move o.fld_1576 N c d q (mvpolyDef_64 N d q) fun _ => rfl
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => ((h K).2 y).1⟩, aux_sym_4684 N q, fun K _ _ O y w g γ m => ?_⟩, fun j => aux_sym_10825.hom _, fun K _ _ => ⟨(h K).1, fun y => ⟨((h K).2 y).2.1, fun γ => (((h K).2 y).2.2 γ).1⟩⟩⟩
  obtain ⟨u, hu⟩ := aux_sym_10825.aux_sym_8322 O w m.1
  obtain ⟨v, aux_sym_6589⟩ := aux_sym_10825.aux_sym_8322 O w m.2
  exact (((h K).2 _).2.1 O).2 ((((h K).2 y).2.2 _).2 O u v hu aux_sym_6589 ((((h K).2 y).2.1 O).1 g))
end aux_sym_7646.D
