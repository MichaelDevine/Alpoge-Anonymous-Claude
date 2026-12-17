module
public import Proofs.Weierstrass.WeierstrassMultisetEq
public import Proofs.Weierstrass.WeierstrassLe2
public import Proofs.Weierstrass.WeierstrassLe3
public import Proofs.Weierstrass.WeierstrassMultisetLt
public import Proofs.Weierstrass.WeierstrassMatrixMultiset
public import Proofs.Weierstrass.WeierstrassMatrixPrimeEq
public import Proofs.Finset.LogFinsetMultisetEq
public import Proofs.Norm.PrimeCoprimeNormEq
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomEq
public import Proofs.NumberField.NumberFieldPlaceValuation14
public import Proofs.Weierstrass.WeierstrassMatrixSubring
public import Proofs.Weierstrass.WeierstrassPrimeLe
public import Proofs.Weierstrass.WeierstrassFinsetProdEq2
public import Proofs.Weierstrass.WeierstrassMod4
public import Proofs.Weierstrass.WeierstrassMod7
public import Proofs.Weierstrass.WeierstrassMod5

@[expose] public section

namespace AuxNs3019



theorem aux_lem_4714 : weierstrassMultisetDef_2 :=
  aux_lem_25263 (aux_lem_3842 aux_lem_12864)
    (aux_lem_20313 aux_lem_12864) (aux_lem_30399 aux_lem_12864)

theorem aux_lem_25451 : weierstrassPrimeDef_54 :=
  aux_lem_19592 aux_lem_4714 (aux_lem_5594 aux_lem_8725)

theorem aux_lem_31304 : weierstrassNumberFieldPrimeDef_20 :=
  aux_lem_9682 aux_lem_33330
    (aux_lem_23715 aux_lem_18740 aux_lem_33493
      (aux_lem_9709 (aux_lem_19483 aux_lem_9590)
        aux_lem_25451 aux_lem_33493))

end AuxNs3019
