module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart2
public import Proofs.AbelianHeights.MatrixAbsMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

def IsCoreArithmeticEqPred344 : Prop := IsMvpolyPolyMatrixExistsPred130 → IsMvpolyPolyMatrixExistsPred98

def IsCoreArithmeticEqPred1368 : Prop := IsMvpolyPolyMatrixExistsPred130 → IsMvpolyPolyMatrixExistsPred30

def IsCoreArithmeticExistsPred330 : Prop :=
  IsMvpolyPolyMatrixExistsPred88 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → IsMvpolyPolyMatrixEqPred4 g M hM) →
    IsAnalyticMatrixEqPred → IsMvpolyPolyMatrixNeZeroPred8 → IsMatrixDetDerivExistsPred → IsMvpolyPolyMatrixExistsPred116 → IsMvpolyPolyMatrixExistsPred52

theorem core_arithmetic_prop_lem_3070 (h_step_hyp_62912 : IsMatrixExistsPred62) (h₃ : IsAbelianHeightsEqPred82)
    (h₄ : IsAbelianHeightsEqPred776) (h₆ : IsAbelianHeightsEqPred1188) (h₇ : IsAbelianHeightsEqPred1046)
    (h₈ : ∀ g, @AbelianHeightsStruct234 g) (h₉ : ∀ g, @PrimeSpectrumStruct6 g) (hAn : IsAnalyticMatrixEqPred)
    (h_step_hyp_1640 : IsAnalyticAbsExistsPred2) (h_step_hyp_1060 : IsMatrixDetDerivExistsPred) (h_step_hyp_20934 : IsMvpolyPolyMatrixExistsPred12)
    (h_step_hyp_26658 : IsMvpolyPolyMatrixExistsPred118) (h_step_hyp_52250 : IsMvpolyPolyMatrixExistsPred104) (h_step_hyp_35448 : IsMvpolyPolyMatrixExistsPred52)
    (h_step_hyp_52428 : IsSchemesCurvesEqPred258) (h_step_hyp_57386 : IsSchemesCurvesEqPred184) (h_step_hyp_47638 : IsSchemesCurvesEqPred392)
    (h_step_hyp_25966 : IsSchemesCurvesEqPred332) (h_exists_hyp_344 : IsSchemesCurvesEqPred128)
    (h_step_hyp_20774 : IsSchemesCurvesEqPred158) (h_step_hyp_60506 : IsSchemesCurvesEqPred228)
    (h_step_hyp_26900 : IsMvpolyPolyMatrixExistsPred130) (h_step_hyp_21256 : IsCoreArithmeticEqPred1368)
    (h_step_hyp_2868 : IsCoreArithmeticEqPred344) (h₁₁ : ∀ g, @SuppStruct4 g) (hH : IsSuppExistsPred2) :
    IsMvpolyPolyMatrixExistsPred128 :=
  polynomial_rings_prop_lem_692 h_step_hyp_62912 h₃ h₄ h₆ h₇ h₈ h₉ hAn h_step_hyp_1640 h_step_hyp_1060 h_step_hyp_20934 h_step_hyp_26658 h_step_hyp_52250 h_step_hyp_35448 h_step_hyp_52428
    h_step_hyp_57386 h_step_hyp_47638 h_step_hyp_25966 h_exists_hyp_344 h_step_hyp_20774 h_step_hyp_60506 (h_step_hyp_21256 h_step_hyp_26900) h₁₁ (h_step_hyp_2868 h_step_hyp_26900) hH

end Arithmetic2.AbelianHeights
