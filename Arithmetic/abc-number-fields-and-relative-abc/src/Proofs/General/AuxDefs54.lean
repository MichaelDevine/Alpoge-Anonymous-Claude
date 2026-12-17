import Proofs.WittVector.WittNumberFieldPlace27
import Proofs.NumberField.NumberFieldMatrixFinrank44
import Proofs.General.AuxLemmas1374
import Proofs.General.AuxDefs53
import Proofs.NumberField.NumberFieldMvpolyPowerSeries5
import Proofs.NumberField.NumberFieldPlaceValuation21
import Proofs.NumberField.NumberFieldMvpolyPoly124
import Proofs.NumberField.NumberFieldDerivationMvpoly61
import Proofs.NumberField.NumberFieldPlaceValuationIff12
import Proofs.NumberField.NumberFieldDerivationMvpoly60
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace104
import Proofs.General.CardLe13
import Proofs.NumberField.NumberFieldMvpolyFinset20
import Proofs.MvPolynomial.MvpolyFinsetCard30

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105 aux_sym_5167.AuxNs105.AuxNs6835 aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.AuxNs108

structure AuxNs5867 : Prop where
  aux_sym_7162 : AuxNs6482
  algebra : AuxNs793
  wide : auxDef_6507
  aux_sym_1233 : auxDef_11698
  input : AuxNs4675
  chain : auxDef_7091
  aux_sym_1567 : auxDef_6085
  aux_sym_9237 : AuxNs312
  linear : AuxNs3055
  inverse : mvpolyMatrixCoeffDef_3
  aux_sym_7090 : auxDef_9689
  aux_sym_10631 : auxDef_8837
  normal : auxDef_5923
  aux_sym_7565 : auxDef_13333
  aux_sym_10066 : wittSubmodulePrimeDef_2
  aux_sym_4734 : AuxNs6505
  aux_sym_9406 : auxDef_1996
  plain : auxDef_4100
  kinds : AuxNs5062
  fld_2221 : auxDef_14001
  decomposition : AuxNs277
  aux_sym_8509 : AuxNs6737
  small : AuxNs6199
  step : AuxNs4864
  aux_sym_7831 : AuxNs4548

theorem aux_lem_26522 (s : AuxNs5867) : numberFieldSumDef_12 := by
  have leaf : ∀ {P}, AuxNs3273 P → P (aux_sym_217 0 1) := fun h => h 0 _ _ (aux_lem_22057 (i := 0) aux_sym_7066)
  have clear := AuxNs272.aux_lem_30010 aux_lem_22519
  have span := aux_sym_280.aux_sym_10562
  have den := AuxNs5399.aux_lem_8192 aux_lem_30585
  have lin := s.linear s.aux_sym_9237
  exact s.small aux_lem_21760 aux_sym_7066 span (s.aux_sym_1567 aux_decl_614 aux_lem_12331)
    (s.aux_sym_9406 span lin (s.aux_sym_10631 span lin s.aux_sym_7090) (s.normal span s.aux_sym_9237 lin s.inverse)
      (s.aux_sym_7565 span s.aux_sym_9237 lin) s.aux_sym_10066 _ (s.aux_sym_4734 span aux_sym_7066 fun a =>
        aux_lem_3422 clear aux_sym_9444.elim a _ _ (aux_lem_22057 (i := 0) aux_sym_7066)))
    (s.plain aux_lem_31905)
    (s.aux_sym_8509 aux_sym_7066 aux_lem_31905 den (leaf AuxNs4522.aux_lem_8883) One.aux_sym_2194
      (s.kinds (aux_lem_7028 aux_lem_26868) (aux_lem_28387 aux_lem_30585))
          (s.fld_2221 den) s.decomposition)
    (s.chain aux_lem_21760 aux_sym_7066 den aux_lem_31905 (leaf aux_lem_7077.2.2)
        (leaf AuxNs4522.aux_lem_24118)
      (leaf AuxNs4522.aux_lem_8883) (s.input span clear)
      (s.aux_sym_1233 aux_lem_21760 aux_sym_7066 (aux_lem_2661 aux_lem_26868)
          (leaf AuxNs4522.AuxNs2212)
        (s.wide aux_lem_21760 aux_sym_7066 (leaf (aux_lem_643 aux_lem_13367)))
        (s.algebra aux_lem_22519 span (s.aux_sym_7162 span))))

theorem aux_lem_6416 (s : AuxNs5867) : AbcRelativeFixedDegreeInternal :=
  have fibre := aux_sym_2892.aux_lem_1603 aux_sym_7066
  s.aux_sym_7831 aux_lem_21760 aux_sym_7066 (aux_lem_10882 AuxNs279.aux_sym_23)
    (fun d => aux_lem_4109 d _ _ (aux_lem_22057 (i := 2) aux_sym_7066) (aux_lem_15423 fibre d fibre.root 1)
      (aux_lem_12761 fibre d 0))
    aux_lem_11366 (s.step aux_lem_21760 aux_sym_7066 aux_decl_851
      (fun d => aux_lem_28302 aux_lem_17423 d _ _ (aux_lem_22057 (i := 2) aux_sym_7066)
          (aux_lem_15423 fibre d fibre.height 1)
        (aux_lem_12761 fibre d 0))
      aux_lem_25718 aux_lem_11366
      (aux_lem_20424 ⟨aux_lem_29657, aux_lem_18251, aux_lem_9679, aux_lem_31342, aux_lem_445,
          aux_lem_16518, aux_decl_981,
        AuxNs5072.aux_lem_7163, AuxNs5072.aux_lem_26359, aux_lem_4736⟩) (aux_lem_26522 s))

end aux_sym_5167.AuxNs1036
