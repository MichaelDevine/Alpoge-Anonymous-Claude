import Proofs.General.AuxLemmas1584
import Proofs.General.SubringCard
import Proofs.Galois.GaloisIntermediateFieldNumberFieldSurjective2
import Proofs.Polynomial.PolyMatrixTrace18
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly137
import Proofs.Polynomial.PolyLocalizationRingHom5
import Proofs.IntermediateField.IntermediateFieldPolyLinearMapIff
import Proofs.Matrix.MatrixDetZmodIff
import Proofs.Matrix.MatrixRingHomZmod7
import Proofs.Matrix.MatrixSubmoduleLinearMapIff8
import Proofs.NumberField.NumberFieldDerivationKaehler6
import Proofs.NumberField.NumberFieldIdealLocalRingNeZero
import Proofs.NumberField.NumberFieldMvpolyMatrixIff4
import Proofs.NumberField.NumberFieldMvpolyMatrixExists4
import Proofs.NumberField.NumberFieldMvpolyMatrix130
import Proofs.NumberField.NumberFieldMvpolyMatrixEq40
import Proofs.Polynomial.PolyMatrixDetIff13
import Proofs.Matrix.MatrixRingHomSubring7
import Proofs.Matrix.MatrixIdealLocalRingEqZero
import Proofs.NumberField.NumberFieldMvpolyMatrix133
import Proofs.NumberField.NumberFieldDerivationMvpoly69
import Proofs.NumberField.NumberFieldMvpolyMatrixExists5
import Proofs.NumberField.NumberFieldMvpolyMatrixMem4
import Proofs.NumberField.NumberFieldMvpolyMatrixEq43
import Proofs.NumberField.NumberFieldMvpolyPowerSeries6
import Proofs.NumberField.NumberFieldDerivationMatrixEq
import Proofs.NumberField.NumberFieldMvpolyMatrix132
import Proofs.NumberField.NumberFieldMvpolyMatrix134
import Proofs.NumberField.NumberFieldMvpolyIdealIff
import Proofs.IntermediateField.IntermediateFieldMatrixRingHomMem2
import Proofs.Localization.LocalizationRingHomAlgHomMem2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix59
import Proofs.NumberField.NumberFieldMvpolyLocalization
import Proofs.NumberField.NumberFieldDerivationMvpoly64
import Proofs.Derivation.DerivationMatrixSubmoduleEq6
import Proofs.Derivation.DerivationMvpolyPolyIff2

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2206

theorem aux_lem_16579 (fn : auxDef_5492) (aux_sym_3795 : aux_sym_2902.auxDef_306) (aux_sym_2804 : H.AuxNs6120) (aux_sym_5344 : aux_sym_67.auxDef_13838) (vb : aux_sym_7961.aux_sym_2010) (ex : aux_sym_6570.primeComplexDef_15) (inj : AuxNs64.auxDef_3965) (aux_sym_3437 : aux_sym_7922.auxDef_5076)
    (aux_sym_939 : aux_sym_7922.auxDef_3080) (star : aux_sym_7922.auxDef_13006) (aux_sym_1028 : aux_sym_7922.primeComplexDef_21) (aux_sym_8806 : aux_sym_7922.complexDef_179) (aux_sym_8261 : AuxNs64.aux_sym_2654) (aux_sym_5387 : aux_sym_3000.coprimeDef_26) (aux_sym_3081 : aux_sym_3000.AuxNs3633) (aux_sym_1168 : aux_sym_3000.aux_sym_10087)
    (aux_sym_2620 : aux_sym_67.complexSumDef_27) (S : aux_sym_10109) (all : AuxNs6498.auxDef_8567 S) : AuxNs3532.auxDef_4949 S := by
  have := R.aux_sym_1508; have := R.aux_sym_3403; have := R.aux_sym_5310; have := R.aux_sym_7045; have := R.aux_sym_158; have := R.push; have := R.aux_sym_229; have := R.aux_sym_9403
  have := R.aux_sym_5928; have := R.aux_sym_2215; have := R.aux_lem_14965; have := R.aux_lem_18073 ex; have := AuxNs998.aux_decl_456; have := PolyMatrixNs12.aux_sym_5430; have := IntermediateFieldDerivationNs50.aux_sym_10972; have := PolyLocalizationNs.aux_lem_508
  have := aux_sym_7961.P.aux_sym_64; have := aux_sym_7961.P.aux_lem_32956; have := aux_sym_7961.P.int; have := aux_sym_8713; have aux_sym_1403 := aux_sym_8472 fn; have := aux_sym_283
  have : AuxNs4880 := aux_sym_5807 (aux_sym_6495 ‹_› ‹_›) ‹_› ‹_›
  have : auxDef_9754 := by apply aux_sym_6276.aux_decl_305; assumption
  have : complexDef_492 := by apply aux_sym_6276.aux_sym_868 <;> assumption
  have : ringHomSubringDef_5 := by apply AuxNs2828.aux_sym_6101 <;> assumption
  have : coprimeDef_2 := by apply aux_sym_9640.aux_sym_4832 <;> assumption
  have : complexDef_643 := by apply aux_sym_9640.aux_sym_6332 <;> assumption
  have : auxDef_11671 := by apply aux_sym_9640.aux_sym_347 <;> assumption
  have : ringHomDef_24 := by apply aux_sym_9640.aux_decl_74 <;> assumption
  have : ringHomDef_87 := by apply aux_sym_7296.aux_sym_1018 <;> assumption
  have : ringHomDef_51 := by apply aux_sym_7296.aux_sym_7916 <;> assumption
  have : auxDef_6004 := by apply aux_sym_7296.aux_decl_279 <;> assumption
  exact aux_sym_425 S (aux_sym_9015.aux_sym_5926 aux_sym_3437 aux_sym_939 star aux_sym_1028 aux_sym_8806 aux_sym_8261 aux_sym_5387 aux_sym_3081 aux_sym_1168 (aux_sym_90 aux_sym_3795) aux_sym_5471.aux_sym_3798 aux_sym_5471.aux_decl_362 (aux_decl_67 aux_sym_5471.aux_decl_362 aux_sym_1403 aux_sym_2804 aux_sym_5344) aux_sym_5471.aux_decl_396 (aux_sym_7961.aux_sym_8648.aux_sym_6135 vb aux_sym_7961.aux_lem_17605) aux_sym_2620 S all)
    (by apply aux_sym_6276.aux_sym_7911 <;> assumption) (by apply AuxNs195.aux_sym_173 <;> assumption) (by apply AuxNs195.aux_decl_363 <;> assumption) (by apply AuxNs195.aux_sym_10146 <;> assumption)
    (by apply AuxNs6655.aux_sym_10046 <;> assumption) (by apply aux_sym_7296.aux_sym_4544 <;> assumption) (by apply AuxNs2828.aux_sym_6327 <;> assumption) (by apply AuxNs195.aux_sym_6317 <;> assumption)
    (by apply AuxNs6461.aux_sym_4986 <;> assumption) (by apply AuxNs6655.aux_sym_9575 <;> assumption) inj

end aux_sym_6671.aux_sym_2206
