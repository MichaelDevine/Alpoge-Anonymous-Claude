import Proofs.General.LogDefs2
import Proofs.MvPolynomial.MvpolyLocalizationOptionExists
import Proofs.MvPolynomial.MvpolyFinsetCoeff20
import Proofs.Valuation.ValuationMvpolyPoly8
import Proofs.MvPolynomial.MvpolyPolyFinsetLt
import Proofs.MvPolynomial.MvpolyIdealLocalRingIff2
import Proofs.MvPolynomial.MvpolyAlgHomCoeffNeZero
import Proofs.IntermediateField.IntermediateFieldValuationDerivation39
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly96
import Proofs.Valuation.ValuationDerivationMvpolyEq4
import Proofs.Derivation.DerivationMvpolyPolyEq22
import Proofs.Derivation.DerivationMvpolyMatrixEq40
import Proofs.Valuation.ValuationDerivationPolyLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation51
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation27
import Proofs.NumberField.NumberFieldMvpolyLocalRingMem
import Proofs.MvPolynomial.MvpolyPolyLocalRing
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly55
import Proofs.MvPolynomial.MvpolyPolyMatrix37
import Proofs.MvPolynomial.MvpolyFinsetCoeff19
import Proofs.MvPolynomial.MvpolyPolyRingHom42
import Proofs.MvPolynomial.MvpolyPolyMatrix94
import Proofs.MvPolynomial.MvpolyPolyRingHom45
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly38
import Proofs.General.AuxLemmas963
import Proofs.Kaehler.KaehlerMvpolyPoly
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero3
import Proofs.NumberField.NumberFieldPlaceMvpolyLe11
import Proofs.IntermediateField.IntermediateFieldValuationDerivation43
import Proofs.Valuation.ValuationPolyCoeffLe
import Proofs.Derivation.DerivationKaehlerLinearMap
import Proofs.Valuation.ValuationPolyLocalRingLt
import Proofs.Valuation.ValuationDerivationPolyEq3
import Proofs.General.AuxLemmas117

namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416

theorem aux_lem_293 : AuxStruct184 where
  sizes := aux_sym_6159.aux_lem_27646
  fld_1733 := aux_sym_6159.aux_lem_20526
  fraction := aux_sym_6159.aux_lem_12359
  aux_sym_3699 := aux_sym_6159.AuxNs1778
  descend := aux_sym_6159.aux_lem_23845
  fld_847 := aux_sym_6159.aux_lem_26239
  aux_sym_6812 := aux_sym_6159.aux_lem_14064 aux_sym_6159.aux_lem_27646 aux_sym_6159.aux_lem_12359 aux_sym_6159.AuxNs1778
    (aux_sym_6159.aux_lem_29357 (AuxNs289.aux_lem_29315 AuxNs289.aux_sym_10260 AuxNs289.aux_lem_27291 AuxNs289.aux_decl_940)
      AuxNs289.aux_lem_5944) aux_sym_6159.aux_lem_13388
  fld_1658 := aux_sym_6159.aux_lem_30498
  fld_2448 := aux_sym_6159.aux_lem_17759
  fld_2383 := AuxNs2660.aux_lem_18213 (AuxNs2660.aux_lem_14522 AuxNs5957.aux_lem_28544 AuxNs2660.aux_lem_13108)
  aux_sym_10751 := AuxNs4368.aux_lem_12964 AuxNs5957.aux_lem_28544 AuxNs2660.aux_lem_13108 AuxNs4368.aux_lem_8197
  base := AuxNs4368.aux_lem_2553
  closure := AuxNs289.aux_lem_5944
  aux_sym_7738 := aux_lem_13822.aux_sym_7738
  count := AuxNs6103.aux_lem_6597
  trdeg := aux_lem_2389
  basis := aux_lem_19259
  evaluation := aux_lem_22658
  basic := AuxNs32.aux_lem_12957
  monic := AuxNs32.aux_lem_4697
  charpoly := AuxNs32.aux_lem_21407
  fld_2666 := AuxNs32.aux_lem_16710
  fld_866 := AuxNs32.aux_lem_32809
  aux_sym_6031 := aux_lem_22141.aux_sym_7066
  root := aux_lem_22141.root 0 _ _ ⟨(aux_lem_22141.aux_sym_7066 0).1, fun _ => le_rfl⟩
  height := aux_lem_22141.quot 0 _ _ ⟨(aux_lem_22141.aux_sym_7066 0).1, fun _ => le_rfl⟩
  sized := aux_sym_6476.sized
  reg := aux_sym_6476.reg
  regular := aux_sym_8882 aux_sym_6476.reg aux_sym_6476.dependent
  transfer := aux_sym_3279 aux_lem_13822.aux_sym_7738 aux_sym_6476.reg aux_sym_6476.aux_sym_4716

theorem aux_lem_31955 : numberFieldFinrankLogDef_77 (fun n β d => auxDef_2572 (n + d) β) fun n β d L => L + auxDef_2572 (n + d) β :=
  aux_sym_7088 aux_lem_13822.aux_sym_7738 aux_sym_6476.reg aux_sym_6476.linear aux_sym_6476.dependent _ _ aux_lem_30205

end aux_sym_5167.AuxNs5494
