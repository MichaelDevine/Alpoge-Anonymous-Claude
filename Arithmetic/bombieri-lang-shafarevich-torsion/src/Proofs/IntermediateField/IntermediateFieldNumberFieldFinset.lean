import Proofs.General.AuxLemmas551
import Proofs.General.AuxLtLemmas
import Proofs.General.AuxLemmas383
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_18764 (hD : mvpolyMatrixComplexDef_37)
    (hT : matrixComplexCardDef_2) (hG : matrixComplexDef_133) (aux_sym_5952 : matrixComplexDef_73)
    (hK : matrixComplexDef_62) (hO : matrixComplexDef_43)
    (h_step_29472 : auxDef_12294) (h_step_17727 : auxDef_3969) :
    numberFieldMvpolyMatrixDef_45 ∧ numberFieldMvpolyMatrixDef_32 :=
  ⟨aux_lem_22406, aux_lem_29458 hD hT hG aux_sym_5952 hK hO h_step_29472 h_step_17727⟩

theorem aux_lem_31814 (hD : mvpolyMatrixComplexDef_37)
    (hT : matrixComplexCardDef_2) (hG : matrixComplexDef_133) (aux_sym_5952 : matrixComplexDef_73)
    (hK : matrixComplexDef_62) (hO : matrixComplexDef_43)
    (h_step_29472 : auxDef_12294) (h_step_17727 : auxDef_3969) :
    numberFieldMvpolyMatrixDef_30 ∧ numberFieldMvpolyMatrixDef_32 :=
  ⟨aux_lem_10136, aux_lem_29458 hD hT hG aux_sym_5952 hK hO h_step_29472 h_step_17727⟩

theorem aux_lem_11202 (hD : mvpolyMatrixComplexDef_37)
    (hT : matrixComplexCardDef_2) (hG : matrixComplexDef_133) (aux_sym_5952 : matrixComplexDef_73)
    (hK : matrixComplexDef_62) (hO : matrixComplexDef_43)
    (h_step_29472 : auxDef_12294) (h_step_17727 : auxDef_3969)
    (hS : auxDef_7702) : intermediateFieldNumberFieldFinrankDef_3 ∧ intermediateFieldNumberFieldFinsetDef_2 ∧ intermediateFieldNumberFieldFinsetDef :=
  ⟨aux_lem_24854, aux_lem_33531 hD hT hG aux_sym_5952 hK hO h_step_29472 h_step_17727 hS,
    aux_lem_30475 hD hT hG aux_sym_5952 hK hO h_step_29472 h_step_17727 hS⟩


theorem aux_lem_30632 : numberFieldMvpolyMatrixDef_45 ∧ numberFieldMvpolyMatrixDef_32 :=
  ⟨aux_lem_22406, aux_lem_25472⟩

theorem aux_lem_24438 : numberFieldMvpolyMatrixDef_30 ∧ numberFieldMvpolyMatrixDef_32 :=
  ⟨aux_lem_10136, aux_lem_25472⟩

theorem aux_lem_16853 :
    intermediateFieldNumberFieldFinrankDef_3 ∧ intermediateFieldNumberFieldFinsetDef_2 ∧ intermediateFieldNumberFieldFinsetDef :=
  ⟨aux_lem_24854, aux_lem_30456, aux_lem_9141⟩


open Module NumberField IsDedekindDomain in
theorem intermediate_field_number_field_eq_lem (g : ℕ) :
    ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AuxNs6036 K)
      (S : Finset (HeightOneSpectrum (𝓞 K))),
      A.dim = g ∧ A.matrixRingHomComplexDef_12 ∧ ∀ w ∉ S, A.algHomDef_122 w := by
  obtain ⟨K, hK, A, σ, Ω, S, hd, h_step_54887, hT, hS⟩ := AuxNs4304.intermediate_field_number_field_eq_lem_3 g
  exact ⟨K, hK, A, S, hd, ⟨σ, Ω, h_step_54887, hT⟩, hS⟩

end aux_sym_5167.aux_sym_6953
