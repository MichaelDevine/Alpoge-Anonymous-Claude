import Proofs.General.AuxLemmas977
import Proofs.Polynomial.PolyComplexNorm2
import Proofs.Polynomial.PolyFinrankComplexLe
import Proofs.Polynomial.PolyComplexNorm3
import Proofs.NumberField.NumberFieldPolyFinrank18
import Proofs.Polynomial.PolyFinrankComplex
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq13

namespace aux_sym_5167.AuxNs191.AuxNs80

theorem aux_lem_22484 :
    ClassFormExistsInternal ∧ ClassFormCountInternal ∧ SignThresholdEffectiveInternal ∧ PositivityStableOrOscillatingInternal ∧
      PositivitySimpleDominantInternal ∧ PositivityTameInternal ∧ PositivityOrderFiveInternal :=
  have h_step_51528 : polyComplexSumDef_7 := aux_lem_12124 aux_lem_21004 aux_lem_10684
  have h_step_54171 : SignThresholdEffectiveInternal := aux_lem_2748 h_step_51528 aux_lem_25176
  have h_step_25417 : computableDef_26 := aux_lem_11845 aux_lem_21004 h_step_51528 aux_lem_25176 h_step_54171
  aux_lem_5966 h_step_54171 aux_lem_4463 h_step_25417 (aux_lem_26726 h_step_54171 h_step_25417 aux_lem_21607)

theorem classFormExists : ClassFormExistsInternal := aux_lem_22484.1

theorem classFormCount : ClassFormCountInternal := aux_lem_22484.2.1

theorem signThresholdEffective : SignThresholdEffectiveInternal := aux_lem_22484.2.2.1

theorem positivityStableOrOscillating : PositivityStableOrOscillatingInternal := aux_lem_22484.2.2.2.1

theorem positivitySimpleDominant : PositivitySimpleDominantInternal := aux_lem_22484.2.2.2.2.1

theorem positivityTame : PositivityTameInternal := aux_lem_22484.2.2.2.2.2.1

theorem positivityOrderFive : PositivityOrderFiveInternal := aux_lem_22484.2.2.2.2.2.2

end aux_sym_5167.AuxNs191.AuxNs80
