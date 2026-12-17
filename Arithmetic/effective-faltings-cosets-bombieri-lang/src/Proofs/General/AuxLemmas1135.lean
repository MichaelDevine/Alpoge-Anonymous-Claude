module
public import Proofs.Computability.PrimeCoprimeLog
public import Proofs.General.AuxLemmas1091
public import Proofs.Finset.FinsetCardListNeZero

@[expose] public section

namespace AuxNs3019

theorem aux_sym_8009 (h : auxDef_7214) : auxDef_9012 :=
  fun κ C hN ↦ h κ C hN aux_sym_737

theorem aux_lem_23812 (h : auxDef_7214)
    (hP : logDef_73) : auxDef_11147 :=
  fun κ C hN ↦ hP _ _ (aux_sym_8009 h κ C hN)

theorem aux_lem_28938 (h : auxDef_7214)
    (hP : logDef_147) : auxDef_10294 :=
  fun κ C hN ↦ hP _ _ (aux_sym_8009 h κ C hN)

theorem aux_lem_15358 (h : auxDef_7989)
    (hM : auxDef_938) : auxDef_365 :=
  fun M₁ hB ↦ hM _ (h M₁ hB)

end AuxNs3019
