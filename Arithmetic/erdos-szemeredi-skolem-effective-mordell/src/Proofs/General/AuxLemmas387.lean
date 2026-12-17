module
public import Proofs.NumberField.NumberFieldPlaceMvpoly47
public import Proofs.MvPolynomial.MvpolyMatrixDet93
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly47
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_15074 (hD : mvpolyMatrixComplexDef_37) (hT : matrixComplexCardDef_2)
    (hG : matrixComplexDef_133) (aux_sym_5952 : matrixComplexDef_73) (hK : matrixComplexDef_62)
    (hO : matrixComplexDef_43) (hAn : matrixComplexDef_198) (h_step_23585 : numberFieldMvpolyMatrixDef_46)
    (h_step_877 : matrixDetComplexDef_26) : measureNumberFieldMvpolyDef_2 := by
  refine hO hAn h_step_23585 fun g => ?_
  obtain ⟨M₁, hM₁, h₁⟩ := hG hD hT g
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_877 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hd τ hτ b z₀ => ?_⟩
  obtain ⟨I, hI⟩ := h₂ M hM ((Dvd.intro_left M₁ rfl).trans hd) τ hτ b z₀ z₀.2
  exact hK hAn g M τ hτ b z₀
    (aux_sym_5952 hAn g M τ hτ b z₀ I hI (h₁ M hM ((Dvd.intro M₂ rfl).trans hd) τ hτ b z₀ I hI))

theorem aux_lem_31402 (h_step_29472 : auxDef_12294)
    (h_step_17727 : auxDef_3969) (hL : numberFieldPlaceMvpolyDef_19)
    (hAlg : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      numberFieldMvpolyMatrixDef_4 g M hM) :
    numberFieldMvpolyMatrixDef_35 ∧ numberFieldMvpolyMatrixDef_14 :=
  ⟨h_step_29472 hL aux_lem_20431 aux_lem_24865 aux_lem_11807 hAlg,
    h_step_17727 hL aux_lem_20431 aux_lem_24865 aux_lem_11807 hAlg⟩

end aux_sym_5167.aux_sym_6953
