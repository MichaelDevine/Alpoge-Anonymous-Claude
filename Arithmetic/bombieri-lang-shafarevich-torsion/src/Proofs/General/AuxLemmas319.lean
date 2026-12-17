import Proofs.General.AuxLemmas79
import Proofs.Galois.GaloisValuationKaehlerMem
import Proofs.Galois.GaloisIntermediateFieldFinrankIff
import Proofs.Galois.GaloisIntermediateFieldKaehlerEq
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq4
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq3
import Proofs.IntermediateField.IntermediateFieldKaehlerSubmoduleLe
import Proofs.General.AuxLemmas144
import Proofs.Derivation.DerivationKaehlerPolyMem
import Proofs.Valuation.ValuationContinuousIUnion
import Proofs.Submodule.SubmoduleIdealSubringNeZero
import Proofs.Submodule.SubmoduleIdealAlgHomEq
import Proofs.IntermediateField.IntermediateFieldSubalgebra
import Proofs.Valuation.ValuationDerivationMatrixLe
import Proofs.NumberField.NumberFieldPlaceMvpoly42
import Proofs.NumberField.NumberFieldMvpolyMatrixNeZero
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq4
import Proofs.NumberField.NumberFieldPlaceMvpolyEq14
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace17
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq5
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq22
import Proofs.MvPolynomial.MvpolyPolyRingHom29
import Proofs.MvPolynomial.MvpolyPolyLocalizationLe2
import Proofs.NumberField.NumberFieldMvpolyPolyEqZero2
import Proofs.NumberField.NumberFieldMvpolyFinrankNeZero
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly45
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero3

namespace aux_sym_5167.AuxNs5216

theorem aux_sym_7389 : AuxNs5867 where
  aux_sym_4610 := aux_lem_3117
  aux_sym_3579 := aux_lem_4739
  aux_sym_8805 := aux_lem_28479
  aux_sym_3835 := aux_lem_31830
  aux_sym_884 := aux_lem_29998
  retraction := aux_lem_31209
  localFrame := aux_lem_5765
  evaluation := aux_lem_31142
  compactness := aux_lem_9668
  aux_sym_6571 := AuxNs5391
  aux_sym_9528 := aux_lem_20185
  aux_sym_5319 := aux_lem_24237
  aux_sym_8212 := aux_lem_24408
  aux_sym_2225 := aux_lem_30013
  aux_sym_3466 := aux_lem_28788
  aux_sym_8495 := aux_lem_11377
  aux_sym_8020 := aux_lem_2514
  aux_sym_7794 := aux_lem_28385
  aux_sym_5941 := aux_lem_28365

theorem aux_sym_8020 : numberFieldMvpolyFinrankDef_21 := (aux_lem_11647 aux_sym_7389 aux_lem_29639).1

theorem aux_sym_7794 : numberFieldPlaceMvpolyDef_29 := (aux_lem_11647 aux_sym_7389 aux_lem_29639).2.1

theorem aux_sym_5941 : auxDef_6439 := (aux_lem_11647 aux_sym_7389 aux_lem_29639).2.2

theorem aux_lem_418 : derivationDef_4 := aux_lem_5765 (aux_lem_31209
  (aux_lem_31830 (aux_lem_28479 aux_lem_3117 aux_lem_4739)) aux_lem_29998)

theorem aux_decl_407 : intermediateFieldMvpolyFinsetDef_3 ∧ intermediateFieldDef_24 ∧ intermediateFieldMvpolyAevalDef_9 :=
  aux_lem_9365 aux_lem_29639 aux_lem_418 aux_lem_31142 aux_lem_9668 AuxNs5391 aux_lem_11377
    aux_lem_33372 aux_lem_27356 aux_lem_6548 aux_lem_11497 aux_lem_27362
    aux_lem_22831 aux_lem_9927 aux_lem_20091 aux_lem_19120
    aux_lem_12729

theorem aux_sym_3601 : intermediateFieldMvpolyFinsetDef_3 := aux_decl_407.1

theorem aux_lem_13834 : intermediateFieldDef_24 := aux_decl_407.2.1

theorem aux_lem_12228 : intermediateFieldMvpolyAevalDef_9 := aux_decl_407.2.2

end aux_sym_5167.AuxNs5216
