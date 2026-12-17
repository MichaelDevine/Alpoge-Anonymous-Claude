module
public import Proofs.Measure.MeasureMvpolyDet
public import Proofs.NumberField.NumberFieldFinrankRingHomEq7
public import Proofs.Measure.MeasurableMeasureIntegralEq15
public import Proofs.Measure.MeasurableMeasureIntegralEq12
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq
public import Proofs.IntermediateField.IntermediateFieldLinIndepRingHomEq2
public import Proofs.General.RingHomAlgHomSubfieldEq
public import Proofs.IntermediateField.IntermediateFieldTraceLinIndep
public import Proofs.Measure.MeasurableMeasureIntegralLe10
public import Proofs.Derivation.DerivationKaehlerLinearMapEq2
public import Proofs.General.AlgHomSubalgebraCoeff
public import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq15
public import Proofs.MvPolynomial.MvpolyRingHomComplexIff
public import Proofs.Measure.MeasureRingHomAlgHomEq
public import Proofs.Measure.MeasureIntermediateFieldMvpolyEq2
public import Proofs.Measure.MeasureMvpolyMatrix9
public import Proofs.Measure.MeasureMatrixComplex8
public import Proofs.Matrix.MatrixDetComplex15
public import Proofs.MvPolynomial.MvpolyMatrixDetNeZero
public import Proofs.Measure.MeasureIntermediateFieldMvpolyEq3
public import Proofs.NumberField.NumberFieldFinrankRingHomEq2
public import Proofs.NumberField.NumberFieldRingHomAlgHomEq4
public import Proofs.NumberField.NumberFieldMvpolyNormEq
public import Proofs.Measure.MeasureMvpolyRingHomLt
public import Proofs.Measure.MeasureMvpolyRingHom2
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpolyEq3
public import Proofs.Matrix.MatrixComplexNormEqZero2
public import Proofs.MvPolynomial.MvpolyMatrixIdealIff4
public import Proofs.Matrix.MatrixComplexExp10
public import Proofs.Measure.MeasurableMeasureIntegralEq4
public import Proofs.Measure.MeasurableMeasureIntermediateFieldLe
public import Proofs.Measure.MeasureIntegralIntermediateFieldEq
public import Proofs.Measure.MeasurableMeasureMvpolyLe
public import Proofs.Measure.MeasureMatrixLinearMap
public import Proofs.Measure.MeasureIntermediateFieldKaehlerEq
public import Proofs.Measure.MeasurableMeasureIntegrableNeZero
public import Proofs.Measure.MeasureMvpolyPolyNeZero
public import Proofs.Measure.MeasureIntegralRingHom
public import Proofs.NumberField.NumberFieldKaehlerLinearMap
public import Proofs.Measure.MeasurableMeasureMvpolyEqZero
public import Proofs.Measure.MeasureIntegrableIntegralLe3
public import Proofs.MvPolynomial.MvpolyPolyMatrixIff3
public import Proofs.NumberField.NumberFieldRingHomComplexEq2
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep4
public import Proofs.NumberField.NumberFieldFinrankRingHomEq5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace
public import Proofs.NumberField.NumberFieldPlaceFinrankEq16
public import Proofs.Scheme.SchemeSheafIntermediateFieldEq
public import Proofs.Complex.RingHomCoprimeComplexEq
public import Proofs.NumberField.NumberFieldMvpolyRingHomEq
public import Proofs.Prime.CoprimeInjective
public import Proofs.Norm.ComplexNormSum
public import Proofs.General.AuxLemmas644

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_27617 : measureMvpolyMatrixDef :=
  aux_lem_19901 aux_lem_21507 aux_lem_9250
    (aux_lem_3621 aux_lem_17691 aux_lem_7043)
    aux_lem_1068 (aux_lem_18462 aux_lem_6035)

theorem aux_lem_5634 : numberFieldMvpolyMatrixDef_33 :=
  aux_lem_10336 aux_lem_17833 aux_lem_13814

theorem aux_lem_17446
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM)
    (h_step_20556 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (hIn : auxDef_10957) (h_step_8071 : mvpolyMatrixRingHomDef_4) : numberFieldMvpolyMatrixDef_47 :=
  aux_lem_13362 hNF h_step_20556 hIn h_step_8071 aux_lem_3337
    aux_lem_27991 aux_lem_15413 aux_lem_13116 aux_lem_23465
    aux_lem_8152 aux_lem_29733 aux_lem_21507
    aux_lem_32569 aux_lem_19369
    aux_lem_32979 aux_lem_1068
    (aux_lem_25006 aux_lem_21507 aux_lem_9250
      aux_lem_17691 aux_lem_7043 aux_lem_665
      aux_lem_30434)
    aux_lem_5994

theorem aux_lem_20986
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM)
    (h_step_20556 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (hIn : auxDef_10957) (h_step_8071 : mvpolyMatrixRingHomDef_4) (hNB : numberFieldMvpolyMatrixDef_53)
    (h_step_29472 : numberFieldMvpolyMatrixDef_35) : numberFieldMvpolyMatrixDef_32 :=
  aux_lem_29899 (aux_lem_17446 hNF h_step_20556 hIn h_step_8071)
    (aux_lem_20441 hNB h_step_29472 aux_lem_9097)

theorem aux_lem_1575
    (h_step_20556 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (hIn : auxDef_10957) (h_step_8071 : mvpolyMatrixRingHomDef_4) : numberFieldMvpolyMatrixDef_5 :=
  aux_lem_17394 h_step_20556 hIn h_step_8071
    (aux_lem_32978 aux_lem_3337 aux_lem_27991)
    aux_lem_15413 aux_lem_13116 aux_lem_23465 aux_lem_8152
    aux_lem_32569 aux_lem_19369

theorem aux_lem_17244
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM)
    (hIn : auxDef_10957) : numberFieldMvpolyMatrixDef_43 :=
  aux_lem_28179 (aux_lem_29634 aux_lem_17465
    aux_lem_5634) hNF hIn aux_lem_8152 aux_lem_31617

theorem aux_lem_23849
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM)
    (h_step_20556 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (hIn : auxDef_10957) (h_step_8071 : mvpolyMatrixRingHomDef_4) (hNB : numberFieldMvpolyMatrixDef_53)
    (h_step_29472 : numberFieldMvpolyMatrixDef_35) (h_step_49295 : numberFieldIdealLogDef_3) : numberFieldMvpolyMatrixDef_37 :=
  aux_lem_30549 (aux_lem_17244 hNF hIn) hNB h_step_29472 h_step_49295
    (aux_lem_17025 (aux_lem_1575 h_step_20556 hIn h_step_8071) aux_lem_17465
      aux_lem_7125 aux_lem_5634 aux_lem_27991
      aux_lem_27617)
    aux_lem_10985 aux_lem_25492 aux_lem_11800

theorem aux_lem_32484
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM)
    (h_step_20556 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (hIn : auxDef_10957) (h_step_8071 : mvpolyMatrixRingHomDef_4) (hNB : numberFieldMvpolyMatrixDef_53)
    (h_step_29472 : numberFieldMvpolyMatrixDef_35) (h_step_49295 : numberFieldIdealLogDef_3) (h_step_51169 : galoisIntermediateFieldNumberFieldDef_8)
    (h_step_41530 : intermediateFieldNumberFieldMvpolyDef_23) (aux_sym_9857 : intermediateFieldNumberFieldMatrixDef_5) :
    intermediateFieldNumberFieldFinsetDef_2 :=
  aux_lem_29003 h_step_51169 h_step_41530 aux_sym_9857 (aux_lem_20986 hNF h_step_20556 hIn h_step_8071 hNB h_step_29472)
    (aux_lem_23849 hNF h_step_20556 hIn h_step_8071 hNB h_step_29472 h_step_49295) (aux_lem_17244 hNF hIn)
    (aux_lem_6659 (aux_lem_1575 h_step_20556 hIn h_step_8071)
      aux_lem_17465 aux_lem_7125 aux_lem_5634
      aux_lem_27991 aux_lem_27617)
    (aux_lem_15075 aux_lem_24865
      (aux_lem_30367 aux_lem_1589 aux_lem_13514)
      aux_lem_20812 aux_lem_24262 aux_lem_31205)
    aux_lem_11894
    (aux_lem_9542 aux_lem_11807
      aux_lem_19383 aux_lem_25834)
    aux_sym_2750

theorem aux_lem_1639
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM)
    (h_step_20556 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (hIn : auxDef_10957) (h_step_8071 : mvpolyMatrixRingHomDef_4) (hNB : numberFieldMvpolyMatrixDef_53)
    (h_step_29472 : numberFieldMvpolyMatrixDef_35) (h_step_49295 : numberFieldIdealLogDef_3) (h_step_51169 : galoisIntermediateFieldNumberFieldDef_8)
    (h_step_41530 : intermediateFieldNumberFieldMvpolyDef_23) (aux_sym_9857 : intermediateFieldNumberFieldMatrixDef_5) :
    intermediateFieldNumberFieldFinsetDef :=
  aux_lem_31981 h_step_51169 h_step_41530 aux_sym_9857 (aux_lem_23849 hNF h_step_20556 hIn h_step_8071 hNB h_step_29472 h_step_49295)
    aux_lem_24865
    (aux_lem_9542 aux_lem_11807
      aux_lem_19383 aux_lem_25834)
    aux_sym_2750

end aux_sym_5167.aux_sym_6953
