import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation20
import Proofs.General.AuxLemmas3
import Proofs.Valuation.ValuationDerivationMatrixLt
import Proofs.NumberField.NumberFieldLocalRingAlgHomMem
import Proofs.Scheme.SchemeLocalRingRingHomMem
import Proofs.Scheme.SchemeSheafValuationEq
import Proofs.Scheme.SchemeSheafKaehlerEq2
import Proofs.Derivation.DerivationSubmoduleIdealIff
import Proofs.Scheme.SchemeSheafDerivationEq
import Proofs.Scheme.SchemeSheafMvpoly3
import Proofs.NumberField.NumberFieldDerivationKaehlerEq3
import Proofs.General.AuxLemmas377
import Proofs.Scheme.SchemeSheafKaehlerEq
import Proofs.Valuation.ValuationDerivationMatrixEq
import Proofs.Derivation.DerivationMatrixDetMem
import Proofs.General.AuxLemmas60
import Proofs.General.AuxLemmas438
import Proofs.NumberField.NumberFieldPlaceFinrank20
import Proofs.MvPolynomial.MvpolyPolyAlgHomExists
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank10
import Proofs.General.AlgHom7
import Proofs.Scheme.SchemeSheafSubmodule2
import Proofs.General.AuxLemmas132
import Proofs.Derivation.DerivationIdealRingHom
import Proofs.Scheme.SchemeSheafLocalization
import Proofs.IntermediateField.IntermediateFieldMvpolyTrace
import Proofs.General.IUnionIff
import Proofs.Ideal.IdealLocalRingLocalizationMem
import Proofs.General.AuxLemmas574
import Proofs.NumberField.NumberFieldNormLog
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq7
import Proofs.MvPolynomial.MvpolyMatrixDetLe5
import Proofs.Matrix.MatrixDetPrimeLe2
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero2
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldEq
import Proofs.Kaehler.KaehlerMatrixDet2
import Proofs.NumberField.NumberFieldPlaceIdealEq5
import Proofs.General.AuxLemmas544
import Proofs.Metric.DistDefs2
import Proofs.NumberField.NumberFieldPlaceLogLe

namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs105 aux_sym_5167.AuxNs105.AuxNs6835

theorem aux_lem_22141 : AuxStruct137 :=
  have s := aux_sym_2892.aux_lem_1603 aux_sym_7066
  { aux_sym_7066 := aux_sym_7066
    bounded := aux_lem_31905
    parameters := aux_sym_6007.parameters
    aux_sym_7738 := aux_sym_6479.aux_sym_340.aux_decl_551
    aux_sym_6674 := One.aux_lem_15977
    minpoly := AuxNs1934.aux_sym_340.aux_lem_20148
    aux_sym_5267 := AuxNs296.aux_lem_24686
    quot := s.height
    tangent := AuxNs6835.AuxNs279.aux_lem_19071
    root := s.root }

open aux_sym_5167.AuxNs416

theorem aux_lem_13822 : AuxStruct120 :=
  have basis := aux_lem_17030 aux_lem_1298
  { aux_sym_7738 := aux_lem_18416
    dual := aux_lem_6449 aux_lem_21100 aux_lem_2576 AuxNs5957.aux_lem_7385
    aux_sym_5544 := fun h => h aux_lem_29158 aux_lem_21100 aux_lem_2308
      (aux_lem_10091 aux_lem_6256 basis aux_lem_17589)
      (aux_lem_25316 (aux_lem_6011 aux_lem_2458 aux_lem_9919 aux_lem_5672
        aux_lem_23809 aux_lem_16950) aux_lem_6256 basis aux_lem_1414
        aux_lem_21100 aux_lem_17589) }

theorem aux_lem_21144 (h : auxDef_10577) : numberFieldFinrankFinsetDef_19 ∧ numberFieldFinrankFinsetDef_30 ∧ numberFieldFinrankFinsetDef_11 := by
  have atlas := aux_lem_30751 aux_lem_31357 aux_lem_5717 aux_lem_1298
    (aux_lem_17030 aux_lem_1298)
  have poly := aux_lem_24193 aux_lem_18416
  have of := aux_lem_11030 aux_lem_18416 atlas
    (aux_lem_12052 (aux_lem_28726 aux_lem_22910 aux_lem_27986) atlas aux_lem_13822.dual
      aux_lem_29158) aux_lem_13822.dual aux_lem_21100 aux_lem_2308 poly
    (aux_lem_10340 aux_lem_18416 poly aux_lem_31337) aux_lem_10486 _ h.2
  have pr := aux_lem_12679 aux_lem_18416 (aux_lem_27517 aux_lem_18416) aux_lem_10486
    (aux_lem_15174 aux_lem_18416)
  have aux_sym_8652 := (of _).1 h.1
  exact ⟨aux_sym_8652, pr.1 aux_sym_8652⟩

end aux_sym_5167.V.AuxNs1303
