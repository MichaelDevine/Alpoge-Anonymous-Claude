import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly44
import Proofs.Derivation.DerivationMvpolyPolyEq2

set_option autoImplicit false
namespace aux_sym_9017.AuxNs2027
theorem aux_sym_5242 : aux_sym_9017.mvpolyOptionAevalDef_16 := by
  intro Ω R _ _ _ _ _ κ _ _ y D h M x l J w d hd d0
  exact mvpoly_option_ne_of_submodule_lem w h.tb (aux_sym_251 Ω x) (fun b => Submodule.subset_span ⟨J b, rfl⟩) hd d0
end aux_sym_9017.AuxNs2027
