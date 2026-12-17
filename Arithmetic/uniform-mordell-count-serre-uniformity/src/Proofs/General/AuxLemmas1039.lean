module

public import Proofs.General.AuxLemmas1052
public import Proofs.General.AuxLemmas1065
public import Proofs.NumberField.NumberFieldPolyIdealExists
public import Proofs.Computability.Computable78
public import Proofs.Weierstrass.WeierstrassComplexNormLt2
public import Proofs.Polynomial.PolyFinsetCard8
public import Proofs.Norm.NormFinsetSum2
public import Proofs.NumberField.NumberFieldPolyFinrankLe22
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLe10
public import Proofs.Norm.ComplexNormSum3
public import Proofs.NumberField.NumberFieldValuationFinrankIff3
public import Proofs.Weierstrass.WeierstrassAlgHomComplex
public import Proofs.NumberField.NumberFieldFinrankIdealIff2
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe2
public import Proofs.Weierstrass.WeierstrassNumberFieldCoprimeEq
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLe8
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEqZero
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix5
public import Proofs.Weierstrass.WeierstrassLogFinsetEq
public import Proofs.Weierstrass.WeierstrassFinsetEq

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157

theorem aux_lem_32751 (hu : weierstrassComplexDef_31) (hf : weierstrassComplexDef_18) (hs : weierstrassComplexNormDef_2) :
    weierstrassNumberFieldZmodDef :=
  have hg := aux_lem_29161 hf
  have hn := aux_lem_6794 hf
  aux_lem_887 aux_lem_33330
    (aux_lem_24543 aux_lem_17281) aux_lem_32284
    (aux_lem_16819
      (aux_lem_8649 hu (aux_lem_16008 hg hn aux_lem_24228)
        aux_lem_19896 hs)
      (aux_lem_8585 hu hg hn aux_lem_23870))

theorem aux_lem_31714 (hu : weierstrassComplexDef_31) (hf : weierstrassComplexDef_18)
    (hs : weierstrassComplexNormDef_2) : auxDef_3197 :=
  have ht := aux_lem_32751 hu hf hs
  have hb := aux_lem_6040 hu
    (aux_lem_16008 (aux_lem_29161 hf) (aux_lem_6794 hf)
      aux_lem_24228)
    (aux_lem_21861 aux_lem_4992) hs
  aux_lem_12371 aux_lem_28867 aux_lem_29881 ht
    aux_lem_18011 _
    (aux_lem_32790
      (aux_lem_30688 aux_lem_33330 aux_lem_3722) aux_lem_1428
      (aux_lem_11208 aux_lem_33330 _ hb)
      (aux_lem_27712 aux_lem_5344))
    (aux_lem_11422
      (aux_lem_15601 aux_lem_33330 aux_lem_6552 aux_lem_16245
        aux_lem_28331 ht)
      (aux_lem_27383 aux_lem_5344))

theorem aux_lem_13474 (hr : auxDef_3197) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d, weierstrassNumberFieldFinrankDef_53 d (1 / 3600) (A d 3599)) :
    weierstrassNumberFieldFinrankDef_37 (auxDef_11648 A) ∧ auxDef_9096 (aux_decl_510 A) ∧
      numberFieldFinrankFinsetDef_13 (auxDef_11212 A) ∧
      numberFieldFinrankFinsetDef_29 (auxDef_13347 A) :=
  have hb := aux_lem_15122 hr aux_lem_21395 A hA
  have hh := aux_lem_11256 A hb
  have he := aux_lem_12400 (aux_lem_16496 aux_lem_5344) hh
  ⟨hb, hh, he, aux_lem_21453 aux_lem_7672 he⟩

theorem aux_lem_13645 (hu : weierstrassComplexDef_31) (hf : weierstrassComplexDef_18) (hs : weierstrassComplexNormDef_2)
    (hz : auxDef_5115) (hl : auxDef_13143) (hp : weierstrassNumberFieldFinrankDef_29) (hj : weierstrassNumberFieldLogDef_5) :
    auxDef_9318 := fun A hA =>
  aux_lem_13474 (aux_lem_31714 hu hf hs) A
    (aux_lem_5945 hz hl hp hj hA)

theorem aux_lem_11036 (h : auxDef_9318) : auxDef_13131 :=
  fun A hA =>
    have hs := aux_lem_23272
      (aux_lem_33419 aux_lem_17301) _ (h A hA).1
    ⟨hs, aux_lem_20756 _ hs⟩

theorem aux_lem_5884 (hu : weierstrassComplexDef_31) (hf : weierstrassComplexDef_18)
    (hs : weierstrassComplexNormDef_2) (hz : auxDef_5115) (hl : auxDef_13143) (hp : weierstrassNumberFieldFinrankDef_29)
    (hj : weierstrassNumberFieldLogDef_5) : auxDef_13131 :=
  aux_lem_11036 (aux_lem_13645 hu hf hs hz hl hp hj)

theorem aux_lem_24702 (hu : weierstrassComplexDef_31) (hf : weierstrassComplexDef_18)
    (hs : weierstrassComplexNormDef_2) (hi : auxDef_2113) (hh : auxDef_4039) (hm : weierstrassDef_67)
    (hg : auxDef_2401) : auxDef_13787 := fun K hK =>
  aux_lem_13680 aux_lem_14024 (aux_lem_31714 hu hf hs) (K 82)
    (aux_le_lem_4051 hK 82) (aux_lem_15453 hi hh hm hg hK)

end AuxNs3019.AuxNs4284
