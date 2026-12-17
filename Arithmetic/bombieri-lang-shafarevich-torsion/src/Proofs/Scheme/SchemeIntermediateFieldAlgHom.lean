import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule7
set_option autoImplicit false
namespace aux_sym_7646.B

theorem aux_lem_7866 : AlgHomStruct → Spec := fun o E Ω R R' _ _ _ _ _ _ _ _ _ j fg li => by
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[E] R' := ⟨j, li.1⟩
  have g : aux_sym_9017.AuxNs360 E R := fun a h => IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one E a
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible h.isIntegral)))
  exact AuxNs238.aux_decl_21 j' ((o.aux_sym_4751.1 E Ω R' R j' fg g li.2).2.1 _ _ (Module.Basis.ofVectorSpace E R).linearIndependent) li.2.1 fg

end aux_sym_7646.B
