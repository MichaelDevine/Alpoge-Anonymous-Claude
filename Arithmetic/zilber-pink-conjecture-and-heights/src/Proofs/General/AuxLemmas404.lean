module
public import Proofs.General.AuxLemmas569

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

theorem aux_lem_25463 : auxDef_2832 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨IsNoetherianRing.of_finite S _, integralClosure.isIntegrallyClosedOfFiniteExtension K,
    integralClosure.isFractionRing_of_finite_extension K L⟩

end aux_sym_5167.aux_sym_6953.AuxNs109
