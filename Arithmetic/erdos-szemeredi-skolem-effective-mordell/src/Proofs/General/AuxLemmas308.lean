module
public import Proofs.NumberField.NumberFieldMvpolyMatrix11
public import Proofs.Measure.MeasureIntegralIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

def auxDef_1711 : Prop := numberFieldPlaceMvpolyDef_39 → numberFieldMvpolyMatrixDef_35

def auxDef_6436 : Prop := numberFieldPlaceMvpolyDef_39 → numberFieldMvpolyMatrixDef_14

def auxDef_8901 : Prop :=
  numberFieldMvpolyMatrixDef_33 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → numberFieldMvpolyMatrixDef_10 g M hM) →
    matrixComplexDef_198 → mvpolyMatrixRingHomDef_21 → matrixDetComplexDef_26 → kaehlerMvpolyMatrixDef → numberFieldMvpolyMatrixDef_22

theorem aux_lem_26176 (h_step_55697 : matrixComplexDef_61) (h₃ : auxDef_1127)
    (h₄ : auxDef_9290) (h₆ : auxDef_14165) (h₇ : auxDef_12708)
    (h₈ : ∀ g, @numberFieldDef_234 g) (h₉ : ∀ g, @numberFieldDef_33 g) (hAn : matrixComplexDef_198)
    (h_step_1423 : measureComplexDef_3) (h_step_877 : matrixDetComplexDef_26) (h_step_18518 : mvpolyMatrixRingHomDef_4)
    (h_step_23585 : numberFieldMvpolyMatrixDef_46) (h_step_46249 : measureNumberFieldMvpolyDef_2) (h_step_31251 : numberFieldMvpolyMatrixDef_22)
    (h_step_46407 : auxDef_8571) (h_step_50802 : auxDef_6328) (h_step_42125 : auxDef_14210)
    (h_step_22957 : auxDef_11464) (h_step_42791 : auxDef_4285)
    (h_step_18378 : auxDef_5299) (h_step_53547 : auxDef_7686)
    (h_step_23787 : numberFieldPlaceMvpolyDef_39) (h_step_18797 : auxDef_6436)
    (h_step_2470 : auxDef_1711) (h₁₁ : ∀ g, @auxDef_4365 g) (hH : numberFieldDef_96) :
    numberFieldMvpolyMatrixDef_48 :=
  aux_lem_11238 h_step_55697 h₃ h₄ h₆ h₇ h₈ h₉ hAn h_step_1423 h_step_877 h_step_18518 h_step_23585 h_step_46249 h_step_31251 h_step_46407
    h_step_50802 h_step_42125 h_step_22957 h_step_42791 h_step_18378 h_step_53547 (h_step_18797 h_step_23787) h₁₁ (h_step_2470 h_step_23787) hH

end aux_sym_5167.aux_sym_6953
