import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly118

set_option autoImplicit false
namespace AuxNs2186.AuxNs3332.C
open AuxNs5946 (aux_sym_7787)

theorem aux_sym_1171 : AuxNs2186.C.auxDef_14011 := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g N x Ψ ι τ Θ a b u m w lam W ac h_step_43669 ⟨o, top, q, X, ch, aux_sym_5928⟩ hb aux_sym_10622
  letI : Algebra aux_sym_7787 K := ((algebraMap F K).comp (algebraMap aux_sym_7787 F)).toAlgebra
  haveI : IsScalarTower aux_sym_7787 F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower aux_sym_7787 K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply aux_sym_7787 F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  exact aux_decl_21 ac.one.1 ac.mul tb f g ac.ext ac.one.2.1 ac.one.2.2 h_step_43669 o top (fun _ => rfl) ch aux_sym_5928 hb aux_sym_10622.2

end AuxNs2186.AuxNs3332.C
