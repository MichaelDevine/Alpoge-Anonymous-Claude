module

public import Proofs.General.AuxLemmas1012
public import Proofs.NumberField.NumberFieldPlaceValuation14
public import Proofs.Weierstrass.WeierstrassMatrixMultiset
public import Proofs.Weierstrass.WeierstrassComplexDeriv4
public import Proofs.Calculus.ComplexDerivTendsto4
public import Proofs.Weierstrass.WeierstrassComplex3
public import Proofs.Norm.PrimeCoprimeNormEq
public import Proofs.Weierstrass.WeierstrassPrimeLe
public import Proofs.Weierstrass.WeierstrassComplexNormLt3
public import Proofs.Weierstrass.WeierstrassPrimeCoprimeEq2
public import Proofs.Weierstrass.WeierstrassLinIndepComplexIff
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe3
public import Proofs.Weierstrass.WeierstrassComplexDerivEqZero
public import Proofs.Submodule.SubmoduleComplexFinsetMem
public import Proofs.Finrank.FinrankZmodCard
public import Proofs.Calculus.ComplexDerivTendstoLe4
public import Proofs.Weierstrass.WeierstrassGalois
public import Proofs.Weierstrass.WeierstrassMatrixLinearMapEq
public import Proofs.Weierstrass.WeierstrassComplexTendsto2
public import Proofs.Weierstrass.WeierstrassComplexNeZero
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLe11
public import Proofs.Submodule.SubmoduleComplexFinset
public import Proofs.Weierstrass.WeierstrassMatrixSubring
public import Proofs.Galois.GaloisIntermediateFieldAlgHomEq
public import Proofs.Weierstrass.WeierstrassMod8
public import Proofs.Weierstrass.WeierstrassComplexEq3
public import Proofs.Norm.ComplexNormSum2
public import Proofs.Complex.LinIndepPrimeComplex
public import Proofs.Complex.LinIndepComplex
public import Proofs.Weierstrass.WeierstrassMod7
public import Proofs.Weierstrass.WeierstrassMultisetLt
public import Proofs.Weierstrass.WeierstrassMultisetEq
public import Proofs.Weierstrass.WeierstrassLe3
public import Proofs.Finset.LogFinsetMultisetEq
public import Proofs.Weierstrass.WeierstrassLe2
public import Proofs.Weierstrass.WeierstrassMatrixPrimeEq
public import Proofs.NumberField.NumberFieldPlaceValuationEqZero
public import Proofs.Weierstrass.WeierstrassComplexFilter
public import Proofs.NumberField.NumberFieldValuationFinrankIff2
public import Proofs.Galois.GaloisNumberFieldIdeal2
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq6
public import Proofs.Weierstrass.WeierstrassAlgHomComplex2
public import Proofs.NumberField.NumberFieldFinrankIdealIff3
public import Proofs.Weierstrass.WeierstrassComplexFinsetEq
public import Proofs.Weierstrass.WeierstrassMod5
public import Proofs.Weierstrass.WeierstrassFinsetProdEq
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomEq
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField17
public import Proofs.Weierstrass.WeierstrassFinsetProdEq2
public import Proofs.NumberField.NumberFieldIdealAlgHomIff
public import Proofs.Weierstrass.WeierstrassExpLogEq
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix3
public import Proofs.IntermediateField.IntermediateFieldMvpolyLocalization7
public import Proofs.Weierstrass.WeierstrassRingHomAlgHom
public import Proofs.Weierstrass.WeierstrassPolyAlgHom5
public import Proofs.Topology.ComplexTendstoNhdsLe2
public import Proofs.Matrix.MatrixDetTrace23
public import Proofs.Weierstrass.WeierstrassMod4
public import Proofs.Weierstrass.WeierstrassComplexDeriv2

@[expose] public section

namespace AuxNs3019

theorem aux_lem_6510 : weierstrassMultisetDef_2 :=
  aux_lem_25263 (aux_lem_3842 aux_lem_12864)
    (aux_lem_20313 aux_lem_12864) (aux_lem_30399 aux_lem_12864)

theorem aux_lem_5646 : weierstrassPrimeDef_54 :=
  aux_lem_19592 aux_lem_6510 (aux_lem_5594 aux_lem_8725)

theorem aux_lem_1428 : weierstrassNumberFieldAlgHomDef_4 :=
  aux_lem_23715 aux_lem_18740 aux_lem_33493
    (aux_lem_9709 (aux_lem_19483 aux_lem_9590)
      aux_lem_5646 aux_lem_33493)

theorem aux_lem_28331 : weierstrassNumberFieldPrimeDef_20 :=
  aux_lem_9682 aux_lem_33330 aux_lem_1428

theorem aux_lem_29161 : auxDef_4645 := fun hf =>
  have ha := aux_lem_28773 hf aux_lem_20397 aux_lem_29806
  aux_lem_10439 hf (aux_lem_25227 hf (aux_lem_25180 hf))
    (aux_lem_638 ha (aux_lem_2364 aux_lem_20397 ha))

theorem aux_lem_6794 : auxDef_1634 := fun hf =>
  have hh := aux_lem_25180 hf
  have ho := aux_lem_31495 hh aux_lem_20397
  aux_lem_11837 aux_lem_14747
    (aux_lem_23491 aux_lem_2196 ho aux_lem_29806 aux_lem_14747)
    (aux_lem_30772 hf hh aux_lem_20397 aux_lem_29806
      aux_lem_2196 ho)

theorem aux_lem_11888 (hu : weierstrassComplexDef_31) (hf : weierstrassComplexDef_18)
    (hs : weierstrassComplexNormDef_2) : weierstrassNumberFieldPrimeDef_12 :=
  have hg := aux_lem_29161 hf
  have hn := aux_lem_6794 hf
  have hb := aux_lem_8649 hu (aux_lem_16008 hg hn aux_lem_24228)
    aux_lem_19896 hs
  have hc := aux_lem_16819 hb
    (aux_lem_8585 hu hg hn aux_lem_23870)
  have ht := aux_lem_887 aux_lem_33330
    (aux_lem_24543 aux_lem_17281) aux_lem_32284 hc
  aux_lem_17538 aux_lem_28867 aux_lem_29881 ht
    aux_lem_18011
    (aux_lem_17100 (aux_lem_30688 aux_lem_33330 aux_lem_3722)
      aux_lem_1428 (aux_lem_9867 aux_lem_33330 hb)
      (aux_lem_29849 aux_lem_5344))
    (aux_lem_14158
      (aux_lem_15601 aux_lem_33330 aux_lem_6552 aux_lem_16245
        aux_lem_28331 ht)
      (aux_lem_11658 aux_lem_5344))

theorem aux_lem_26381 (hu : weierstrassComplexDef_31) (hf : weierstrassComplexDef_18) (hs : weierstrassComplexNormDef_2)
    (hj : auxDef_4149) : auxDef_13545 := fun h =>
  aux_lem_11636 (aux_lem_11888 hu hf hs) aux_lem_21395 (hj h)

theorem aux_lem_14756 : auxDef_966 :=
  aux_lem_14881 aux_lem_14024

theorem aux_lem_27793 (hu : weierstrassComplexDef_31) (hf : weierstrassComplexDef_18)
    (hs : weierstrassComplexNormDef_2) (hz : auxDef_9450) : auxDef_2453 := fun h =>
  aux_lem_14756 (aux_lem_11888 hu hf hs) (hz h)

end AuxNs3019
