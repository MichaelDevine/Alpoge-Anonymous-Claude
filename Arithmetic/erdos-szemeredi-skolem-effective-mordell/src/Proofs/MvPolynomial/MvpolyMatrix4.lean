module
public import Proofs.Matrix.MatrixSubmonoidComplex
public import Proofs.MvPolynomial.MvpolyMatrixIdeal13
public import Proofs.General.AuxLemmas335
public import Proofs.NumberField.NumberFieldMvpolyMatrix25
public import Proofs.Measure.MeasureNumberFieldMvpoly4
public import Proofs.Matrix.MatrixComplexContinuousLe2
public import Proofs.Measure.MeasurableMeasureComplexEqZero
public import Proofs.NumberField.NumberFieldMvpolyIdealLe3
public import Proofs.Matrix.MatrixComplexExpEq6
public import Proofs.NumberField.NumberFieldMvpolyIdealNeZero
public import Proofs.Measure.MeasureIntermediateFieldMvpolyNeZero2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq8
public import Proofs.Matrix.MatrixComplexEq5
public import Proofs.Matrix.MatrixPrimeFinsetEq
public import Proofs.Submodule.SubmoduleIdealLocalization2
public import Proofs.Polynomial.PolyLocalizationAlgHom
public import Proofs.Measure.MeasurableMeasureMatrix
public import Proofs.General.AuxLemmas65
public import Proofs.MvPolynomial.MvpolyIdealRingHomEqZero
public import Proofs.MvPolynomial.MvpolyMatrixRingHom8
public import Proofs.Measure.MeasureIntermediateFieldNumberFieldLe2
public import Proofs.Measure.MeasureIntermediateFieldMvpolyMem
public import Proofs.Matrix.MatrixDetComplexEq3
public import Proofs.Matrix.MatrixComplex11
public import Proofs.Matrix.MatrixDetRingHom16
public import Proofs.Matrix.MatrixDetRingHomLe2
public import Proofs.MvPolynomial.MvpolyMatrixDet41
public import Proofs.Matrix.MatrixComplexDerivLe12
public import Proofs.Matrix.MatrixLinearMapComplex12
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly57
public import Proofs.Matrix.MatrixComplexDerivLe
public import Proofs.Matrix.MatrixComplexExp
public import Proofs.MvPolynomial.MvpolyMatrixIdealIff
public import Proofs.Matrix.MatrixDetLinearMapEq5
public import Proofs.MvPolynomial.MvpolyIdealRingHom2
public import Proofs.Matrix.MatrixDetComplex55
public import Proofs.Matrix.MatrixComplexExp8
public import Proofs.Matrix.MatrixComplexExp3
public import Proofs.MvPolynomial.MvpolyMatrixComplexEq15
public import Proofs.Measure.MeasureIntermediateFieldNumberFieldEq2
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq22
public import Proofs.Measure.MeasureMvpolyMatrix
public import Proofs.Convex.ConvexMvpolyMatrixIff

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial

theorem aux_lem_7020
    (h_step_11489 : matrixDetComplexDef_27) (hMul : matrixComplexDef_81) (aux_sym_7634 : matrixComplexDef_91)
    (h_step_26780 : matrixDef_62) (h_step_49374 : matrixComplexDerivDef_29)
    (h_step_13641 : auxDef_2150) (hQP : matrixComplexExpDef_31) (hB : matrixComplexDef_192)
    (h_step_36792 : auxDef_4317) (h_step_8213 : auxDef_7496) (h_step_23968 : auxDef_9010)
    (h_step_43811 : matrixComplexDerivDef_30) (h_step_39647 : auxDef_6909)
    (h_step_3788 : auxDef_12457) (h_step_44120 : matrixComplexDerivDef_33)
    (h_step_8420 : matrixComplexDerivDef) (h_step_34042 : auxDef_10832)
    (h_step_50352 : auxDef_690) (h_step_17875 : matrixComplexDef_167) (h_step_17529 : matrixComplexDef_70)
    (h_step_27454 : auxDef_7360) (h_step_55697 : auxDef_5155) (hInj : matrixComplexDef_117)
    (h_step_877 : matrixLinIndepComplexDef_2) (h_step_9363 : mvpolyMatrixComplexDef_46) (h_step_5210 : mvpolyMatrixComplexDef_54)
    (h_step_47995 : matrixComplexDef_173) (h_step_13361 : mvpolyIdealLocalizationDef_3)
    (h_step_39645 : complexDerivNhdsDef) : auxDef_4913 := by
  have hE := h_step_36792 h_step_9363 h_step_55697 h_step_5210
  have h_step_51950 := h_step_8213 hInj h_step_877 h_step_55697
  have h_step_8240 := h_step_23968 hQP hInj
  have aux_sym_5952 := h_step_39647 hQP h_step_55697 (h_step_3788 h_step_44120 h_step_55697 hInj hQP h_step_8420)
  have hS := h_step_50352 h_step_47995 (h_step_34042 h_step_55697)
  have h_step_20964 := h_step_13641 h_step_49374
  intro g hg
  obtain ⟨M₁, hM₁, hsep⟩ := aux_lt_lem_618 hB hE h_step_51950 h_step_8240 h_step_43811 hInj aux_sym_5952 hS g
  obtain ⟨M₂, hM₂, hcong⟩ :=
    aux_lt_lem_809 hB hE h_step_51950 h_step_8240 h_step_43811 hInj aux_sym_5952 h_step_11489 hMul h_step_17529 h_step_17875 g
  obtain ⟨M₃, h_step_10582, h4, h_step_16355⟩ := h_step_39645 g hg
  refine ⟨M₁ * M₂ * M₃, by positivity, dvd_mul_of_dvd_right h4 (M₁ * M₂),
    fun M hM aux_sym_2075 => ⟨?_, ?_, ?_⟩⟩
  · exact hsep M hM (dvd_trans ⟨M₂ * M₃, by ring⟩ aux_sym_2075)
  · exact aux_lem_29630 g M hMul aux_sym_7634 h_step_26780
      (hcong M hM (dvd_trans ⟨M₁ * M₃, by ring⟩ aux_sym_2075))
  · have : NeZero M := ⟨hM.ne'⟩
    have h3 : M₃ ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ aux_sym_2075
    refine ⟨?_, fun s hs => h_step_13361 _ (idealDef_48 g M) _ (h_step_20964 g M) (h_step_16355 M hM h3 s hs)⟩
    choose u hu hnot using h_step_27454 g M (dvd_trans h4 h3)
    refine ⟨u, fun v j => hu v j, fun hmem => ?_⟩
    obtain ⟨v, -, aux_sym_6589⟩ := (h_step_20964 g M).prod_mem_iff.mp hmem
    exact hnot v aux_sym_6589

theorem aux_lem_20049 (h_step_55697 : auxDef_5155) (hInj : matrixComplexDef_117)
    (h_step_877 : matrixLinIndepComplexDef_2) (h_step_9363 : mvpolyMatrixComplexDef_46) (h_step_5210 : mvpolyMatrixComplexDef_54)
    (h_step_8213 : auxDef_7496) (h_step_47995 : matrixComplexDef_173)
    (h_step_13361 : mvpolyIdealLocalizationDef_3) (h_step_39645 : complexDerivNhdsDef) : auxDef_4913 :=
  aux_lem_7020 aux_lem_29930 aux_lem_18577
    aux_lem_2255 aux_lem_7394 aux_lem_29984
    aux_lem_28767 aux_lem_31008 aux_lem_8064
    aux_lem_33064 h_step_8213 aux_lem_20684 aux_lem_31866
    aux_lem_22650 aux_lem_3689 aux_lem_8825
    aux_lem_20665 aux_lem_32780 aux_lem_31669
    aux_lem_32277 aux_lem_9224 aux_lem_19350 h_step_55697 hInj h_step_877 h_step_9363
    h_step_5210 h_step_47995 h_step_13361 h_step_39645

theorem aux_lem_31415 : auxDef_8400 :=
  aux_lem_28767 aux_lem_29984

theorem aux_lem_26562 : idealAlgHomDef_3 :=
  aux_lem_30245 aux_lem_11692

theorem aux_lem_28364 (h_step_877 : matrixLinIndepComplexDef) (h_step_38945 : mvpolyMatrixFinrankDef)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : numberFieldMvpolyMatrixDef_58 g M hM :=
  aux_lem_4130 aux_lem_15788 aux_lem_19742
    aux_lem_4365 aux_lem_13112 aux_lem_31008 h_step_877
    h_step_38945 aux_lem_23509 aux_lem_17469 aux_lem_30645
    aux_lem_22121 g M hM h2

theorem aux_lem_28840 (h_step_877 : matrixLinIndepComplexDef) (h_step_38945 : mvpolyMatrixFinrankDef)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : numberFieldMvpolyMatrixDef_8 g M hM :=
  aux_lem_6932 aux_lem_15788 aux_lem_19742
    aux_lem_4365 aux_lem_13112 aux_lem_31008 h_step_877
    h_step_38945 aux_lem_23509 aux_lem_17469 aux_lem_30645
    aux_lem_22121 aux_lem_15239 aux_lem_31820
    g M hM h2

theorem aux_lem_6984
    (h_step_15261 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → mvpolyMatrixRingHomDef g M hM)
    (h_step_51264 : matrixRingHomComplexDef_5) (h_step_55697 : auxDef_5155) (hInj : matrixComplexDef_117)
    (h_step_877 : matrixLinIndepComplexDef_2) (h_step_9363 : mvpolyMatrixComplexDef_46) (h_step_5210 : mvpolyMatrixComplexDef_54)
    (h_step_8213 : auxDef_7496) (h_step_47995 : matrixComplexDef_173) :
    auxDef_9123 :=
  aux_lem_29103 (aux_lem_21812 (aux_lem_32780 h_step_55697))
    h_step_15261
    (fun g => aux_lt_lem_618 aux_lem_8064
      (aux_lem_33064 h_step_9363 h_step_55697 h_step_5210) (h_step_8213 hInj h_step_877 h_step_55697)
      (aux_lem_20684 aux_lem_31008 hInj) aux_lem_31866 hInj
      (aux_lem_22650 aux_lem_31008 h_step_55697
        (aux_lem_3689 aux_lem_8825 h_step_55697 hInj
          aux_lem_31008 aux_lem_20665))
      (aux_lem_31669 h_step_47995 (aux_lem_32780 h_step_55697)) g)
    h_step_51264 (aux_lem_25893 aux_lem_26121)

theorem aux_lem_13451 (h_step_877 : matrixLinIndepComplexDef) (h_step_38945 : mvpolyMatrixFinrankDef)
    (h_step_48495 : auxDef_9123) : numberFieldMvpolyMatrixDef_46 :=
  aux_lem_25170 aux_lem_15788 aux_lem_19742
    aux_lem_4365 aux_lem_13112 aux_lem_31008 h_step_877
    h_step_38945 aux_lem_23509 aux_lem_17469 aux_lem_30645
    aux_lem_22121 aux_lem_11329 h_step_48495

theorem aux_lem_6950
    (h : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      numberFieldMvpolyMatrixDef_6 g M hM ∧ measureNumberFieldMvpolyDef g M hM) : measureNumberFieldMvpolyDef_2 :=
  aux_lem_21244 h

end aux_sym_5167.aux_sym_6953
