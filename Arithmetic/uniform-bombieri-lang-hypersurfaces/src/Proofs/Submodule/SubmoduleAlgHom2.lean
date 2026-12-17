import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem12

set_option autoImplicit false
namespace aux_sym_9017.AuxNs1754
open AuxNs5946 (aux_sym_7787)

theorem aux_sym_1029 : aux_sym_9017.submoduleAlgHomProdDef := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g M x Ψ a X l e h δ lam W ρ w c c₀ aux_sym_1303 sub top ch aux_sym_9461 aux_sym_5737 aux_sym_10622 hρ γ hγ v aux_sym_6589
  letI : Algebra aux_sym_7787 K := ((algebraMap F K).comp (algebraMap aux_sym_7787 F)).toAlgebra
  haveI : IsScalarTower aux_sym_7787 F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower aux_sym_7787 K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply aux_sym_7787 F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  obtain rfl := ch.mon.1
  exact AuxNs4330.alg_hom_prod_mem_of_mvpoly_lem tb f g (fun _ m => Submodule.subset_span m) aux_sym_1303.one.1 aux_sym_1303.mul aux_sym_1303.wr aux_sym_1303.ext sub top ch.ne.1 ch.ne.2 ch.mem.1 ch.mem.2 ch.mon.2 aux_sym_9461 aux_sym_5737 aux_sym_10622.2 hρ γ hγ v aux_sym_6589

end aux_sym_9017.AuxNs1754
