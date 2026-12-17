module
public import Proofs.Weierstrass.WeierstrassDetPrime
public import Proofs.General.AuxLemmas1094
public import Proofs.Weierstrass.WeierstrassTendstoNhds
public import Proofs.Weierstrass.WeierstrassMatrix
public import Proofs.General.AuxEqLemmas26
public import Proofs.MvPolynomial.MvpolyLinIndepRingHom
public import Proofs.MvPolynomial.MvpolyPolyMatrix118
public import Proofs.MvPolynomial.MvpolyMatrixDetExists6
public import Proofs.Weierstrass.WeierstrassMatrixPrime
public import Proofs.MvPolynomial.MvpolyMatrixDetEq49
public import Proofs.Weierstrass.WeierstrassValuationPolyLt
public import Proofs.Weierstrass.WeierstrassValuationExpLt
public import Proofs.Weierstrass.WeierstrassValuationExpDefs
public import Proofs.Prime.PrimeExpEq
public import Proofs.Weierstrass.WeierstrassMod9
public import Proofs.Prime.PrimeLt
public import Proofs.Weierstrass.WeierstrassMod10
public import Proofs.General.LogLe24
public import Proofs.Weierstrass.WeierstrassEq

@[expose] public section

namespace AuxNs3019

theorem aux_lem_18506 : primeDef_98 ∧ primeDef_88 ∧ primeDef_7 :=
  aux_lem_14556 aux_lem_31530 aux_lem_20235
    aux_lem_30090 aux_lem_9740

theorem aux_lem_2276 (hA : auxDef_5400)
    (h_step_38974 : auxDef_1149) : auxDef_10409 :=
  h_step_38974 aux_lem_32533.1 aux_sym_9664 aux_lem_18857 hA

theorem aux_lem_28886 (hA : auxDef_5400) (hU : auxDef_12740)
    (hP : auxDef_2105) : primeLogFinsetDef_9 aux_sym_8617 :=
  hP aux_lem_32533.1 aux_sym_9664 aux_lem_18857 (hU hA aux_lem_18857)
    (aux_lem_22423 aux_lem_18857) (aux_lem_761 aux_lem_25833)
    aux_lem_33398 aux_lem_31900

theorem aux_sym_5922 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (hL : auxDef_4640) (h_step_22293 : finsetCardDef_45) (h_step_3341 : auxDef_5970)
    (hE : auxDef_10699) : auxDef_5999 := fun K hK ↦
  hE K (hL K aux_lem_32533.2.1 (aux_lem_28886 hA hU hP)
      aux_lem_18506.2.1 aux_lem_18506.2.2 (hS K hK))
    (h_step_3341 (aux_lem_2276 hA h_step_38974) aux_lem_32533.2.1 h_step_22293)

theorem aux_lem_26116 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (hL : auxDef_4640) (h_step_22293 : finsetCardDef_45) (h_step_3341 : auxDef_5970)
    (hE : auxDef_10699) (hD : auxDef_11310) : auxDef_8120 :=
  fun K hK ↦ hD _ (aux_sym_5922 hA h_step_38974 hU hP hS hL h_step_22293 h_step_3341 hE K hK)

theorem aux_lem_12970 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (h_step_22293 : finsetCardDef_45) (hT : auxDef_11761)
    (hR : auxDef_10941) : auxDef_5896 := fun K hK ↦
  hR _ aux_lem_6661 aux_lem_8496
    (hT K aux_lem_32533.2.2.2 (aux_lem_2276 hA h_step_38974)
      (aux_lem_28886 hA hU hP) aux_lem_18506.1 aux_lem_18506.2.1
      aux_lem_18506.2.2 (hS K hK) h_step_22293)

theorem aux_lem_11840 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (h_step_22293 : finsetCardDef_45) (hT : auxDef_11761)
    (hR : auxDef_10941) (hC : auxDef_2778) :
    auxDef_639 := fun K hK ↦
  hC _ aux_sym_9664 (aux_lem_12970 hA h_step_38974 hU hP hS h_step_22293 hT hR K hK)

theorem aux_lem_26235 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (hL : auxDef_4640) (h_step_22293 : finsetCardDef_45) (h_step_3341 : auxDef_5970)
    (hE : auxDef_10699) (hT : auxDef_11761)
    (hR : auxDef_10941) (hC : auxDef_2778)
    (hI : auxDef_8524) : auxDef_6113 := fun K c hK hc ↦
  hI c (auxDef_7795 K) (auxDef_3712 K) hc
    (aux_sym_5922 hA h_step_38974 hU hP hS hL h_step_22293 h_step_3341 hE K hK)
    (aux_lem_2276 hA h_step_38974) aux_lem_32533.2.2.1 aux_lem_32533.2.1
    (aux_lem_11840 hA h_step_38974 hU hP hS h_step_22293 hT hR hC K hK)

theorem aux_lem_24960 (hA : auxDef_5400) (h_step_38974 : auxDef_1149)
    (hU : auxDef_12740) (hP : auxDef_2105) (hS : auxDef_859)
    (hL : auxDef_4640) (h_step_22293 : finsetCardDef_45) (h_step_3341 : auxDef_5970)
    (hE : auxDef_10699) (hSM : logDef_134)
    (hMin : logDef_123) : auxDef_13126 := fun K hK ↦
  hMin _ (aux_sym_5922 hA h_step_38974 hU hP hS hL h_step_22293 h_step_3341 hE K hK)
    (hSM aux_sym_1092 aux_lem_4849) aux_lem_32533
    aux_lem_32404

end AuxNs3019
