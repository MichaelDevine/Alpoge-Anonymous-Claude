import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq15
set_option autoImplicit false

namespace aux_sym_7646.C

theorem aux_lem_27755 : AuxStruct259 → intermediateFieldNumberFieldFinrankDef_39 := fun o => by
  have a : Computable fun s : ℕ => s * s := ((o.fld_1204 id id).2 Computable.id Computable.id).2.1
  have b : Computable fun s : ℕ => (s * s).factorial := ((o.fld_1204 _ _).2 a a).2.2.2
  have c : Computable fun s : ℕ => (s * s).factorial + 2 := ((o.fld_1204 _ fun _ => 2).2 b (Computable.const 2)).1
  exact ⟨fun s => ((s * s).factorial + 2) ^ 4, ((o.fld_1204 _ fun _ => 4).2 c (Computable.const 4)).2.2.1, fun s K Ω _ _ _ _ _ M l p => aux_sym_1594.aux_decl_21 o.traceDual o.hull l p⟩
end aux_sym_7646.C
