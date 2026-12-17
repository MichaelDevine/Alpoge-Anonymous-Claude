module
public import Proofs.Computability.Computable127
public import Proofs.General.AuxLemmas1052
public import Proofs.Weierstrass.WeierstrassPadicIdealIff5
public import Proofs.Weierstrass.WeierstrassPadicIdeal9
public import Proofs.Weierstrass.WeierstrassPrimeFinset4
public import Proofs.Weierstrass.WeierstrassPadicPrime4
public import Proofs.Weierstrass.WeierstrassPadicPrime16
public import Proofs.Weierstrass.WeierstrassPrimeList
public import Proofs.Weierstrass.WeierstrassPadicPoly
public import Proofs.Weierstrass.WeierstrassPadicPrime12
public import Proofs.Weierstrass.WeierstrassPadicIdealIff3
public import Proofs.Weierstrass.WeierstrassPadicPrimeLe
public import Proofs.Weierstrass.WeierstrassPadicIdealIff4
public import Proofs.Weierstrass.WeierstrassPadicPrimeLt3
public import Proofs.Padic.PadicPrime
public import Proofs.Weierstrass.WeierstrassPadicIdeal7
public import Proofs.Weierstrass.WeierstrassPadicPrime11
public import Proofs.Weierstrass.WeierstrassPadicLocalRingIff
public import Proofs.Finset.FinsetCardList2
public import Proofs.Weierstrass.WeierstrassMatrixPrimeNeZero
public import Proofs.Weierstrass.WeierstrassPadicIdealIff
public import Proofs.Weierstrass.WeierstrassEq2
public import Proofs.Weierstrass.WeierstrassPadicIdealMem
public import Proofs.Weierstrass.WeierstrassPadicPrimeLt
public import Proofs.Weierstrass.WeierstrassPadicPrimeEq
public import Proofs.Weierstrass.WeierstrassPadicIdeal6
public import Proofs.Weierstrass.WeierstrassPadicMatrixLe
public import Proofs.Weierstrass.WeierstrassPadicAlgHomLt
public import Proofs.Weierstrass.WeierstrassPadicPrimeEq2
public import Proofs.Weierstrass.WeierstrassMod13
public import Proofs.Weierstrass.WeierstrassPadicNormLt
public import Proofs.Weierstrass.WeierstrassPadicPrimeLt2
public import Proofs.Weierstrass.WeierstrassPadicPrime3
public import Proofs.Weierstrass.WeierstrassPadicPrime14
public import Proofs.Weierstrass.WeierstrassPadicPrime13
public import Proofs.Weierstrass.WeierstrassPadicIdealEq
public import Proofs.Weierstrass.WeierstrassPadicPrime10
public import Proofs.Weierstrass.WeierstrassPadicPrime8
public import Proofs.Weierstrass.WeierstrassPadicPrime9
public import Proofs.Weierstrass.WeierstrassPadicIdealEq2
public import Proofs.Weierstrass.WeierstrassPadicIdealIff6
public import Proofs.Weierstrass.WeierstrassPadicIdeal4
public import Proofs.Weierstrass.WeierstrassPadic
public import Proofs.Weierstrass.WeierstrassPadicIdealEq4

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531

theorem aux_lem_31349 : weierstrassDef_36 :=
  aux_lem_11992 aux_lem_32822

theorem aux_lem_22502 : weierstrassPrimeDef_53 := aux_lem_31941 aux_lem_27298

theorem aux_lem_32672 : weierstrassPrimeDef_43 :=
  aux_lem_28843 (aux_lem_26262 aux_lem_13127)
    (aux_lem_25781 aux_lem_30276 aux_lem_22853 aux_lem_13127)
    (fun _ => aux_lem_18830 aux_lem_20097 aux_lem_11284
      aux_lem_14251 (aux_lem_17247 aux_lem_13395)
      (aux_lem_7595 aux_lem_13395))
    fun _ => aux_lem_31651 aux_lem_5168 aux_lem_9031
      (aux_lem_13665 aux_lem_13395)

theorem aux_lem_26143 : weierstrassPrimeDef_32 :=
  aux_lem_4670 aux_lem_18606 aux_lem_22502 aux_lem_32672

theorem aux_lem_5100 : weierstrassDef_13 :=
  (aux_lem_13315 aux_lem_26143).1

theorem aux_lem_1905 : weierstrassDef_44 :=
  (aux_lem_13315 aux_lem_26143).2

theorem aux_lem_1122 : weierstrassPrimeDef_11 :=
  aux_lem_28397 (aux_lem_32009 aux_lem_5720)

theorem aux_lem_27997 : weierstrassPrimeDef_7 :=
  aux_lem_16095 aux_lem_9590 aux_lem_5720
    aux_lem_6144

theorem aux_lem_2790 : weierstrassPrimeNormDef_2 := aux_lem_16738 aux_lem_13274

theorem aux_lem_33456 : weierstrassPrimeDef_26 := aux_lem_18130 aux_lem_6299

theorem aux_lem_22099 : auxDef_5786 :=
  aux_lem_9589 aux_lem_9644
    (aux_lem_4900 aux_lem_21365 aux_lem_13274) aux_lem_5671
    (aux_lem_13654 aux_lem_6299)
    (aux_lem_32480 aux_lem_6299)
    (aux_lem_33480 aux_lem_33456 (aux_lem_25214 aux_lem_33456))
    (aux_lem_32159 aux_lem_6299 aux_lem_33456
      (aux_lem_25214 aux_lem_33456))

theorem aux_lem_23923 : weierstrassPrimeDef_56 :=
  aux_lem_22099 aux_lem_27997 aux_lem_2790

theorem aux_lem_14474 : auxDef_12968 :=
  aux_lem_25767 aux_lem_3750 aux_lem_2236 fun h =>
    aux_lem_33541 aux_lem_21365 aux_lem_23782
      (aux_lem_2664 aux_lem_6299)
      (aux_lem_9630 h aux_lem_23782)

theorem aux_lem_27227 : weierstrassPrimeDef_2 :=
  aux_lem_14474 aux_lem_27997 aux_lem_6510

theorem aux_lem_6235 : weierstrassPrimeCardDef :=
  aux_lem_25060 aux_lem_22502 aux_lem_32672 aux_lem_27997
    aux_lem_23923 aux_lem_27227

theorem aux_lem_2373 : weierstrassDef_40 :=
  ⟨aux_lem_21285 aux_lem_18606,
    aux_lem_10485 aux_lem_1122 aux_lem_27227⟩

end AuxNs3019
