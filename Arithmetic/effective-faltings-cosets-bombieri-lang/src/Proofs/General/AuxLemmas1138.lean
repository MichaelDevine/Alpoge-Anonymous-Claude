module
public import Proofs.Polynomial.PolyPrimeLog3
public import Proofs.General.AuxLemmas1096
public import Proofs.General.AuxLemmas1128
public import Proofs.Weierstrass.WeierstrassPrimeCoprimeEqZero
public import Proofs.Weierstrass.WeierstrassPrimeCoprimeIff
public import Proofs.Finset.FinsetCardSumLe12

@[expose] public section

namespace AuxNs3019

theorem aux_lem_2797 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (hL : auxDef_4640) (h_step_22293 : finsetCardDef_45) (h_step_3341 : auxDef_5970)
    (hE : auxDef_10699)
    (hI : auxDef_7338) : auxDef_4702 := fun K c hK hc ↦
  hI c (auxDef_7795 K) aux_lem_32533 (aux_lem_2276 hA h_step_38974)
    (aux_sym_5922 hA h_step_38974 hU hP hS hL h_step_22293 h_step_3341 hE K hK) hc

theorem aux_lem_11043 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (hL : auxDef_4640) (h_step_22293 : finsetCardDef_45) (h_step_3341 : auxDef_5970)
    (hE : auxDef_10699)
    (hR : auxDef_10520) (hI : auxDef_1503) :
    auxDef_10549 := fun K c hK hc ↦
  hI c (auxDef_7795 K) aux_lem_32533 (aux_lem_2276 hA h_step_38974) (hR c hc)
    (aux_sym_5922 hA h_step_38974 hU hP hS hL h_step_22293 h_step_3341 hE K hK)

theorem aux_lem_13004 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (hL : auxDef_4640) (h_step_22293 : finsetCardDef_45) (h_step_3341 : auxDef_5970)
    (hE : auxDef_10699)
    (hR : auxDef_668) (hI : auxDef_11516) :
    auxDef_9518 := fun K E hK hM ↦
  hI (auxDef_7795 K) E aux_lem_32533 (aux_lem_2276 hA h_step_38974)
    (hR E aux_lem_9073 hM)
    (aux_lem_18048 aux_lem_32479 aux_lem_9073) aux_lem_24098
    (aux_sym_5922 hA h_step_38974 hU hP hS hL h_step_22293 h_step_3341 hE K hK)

end AuxNs3019
