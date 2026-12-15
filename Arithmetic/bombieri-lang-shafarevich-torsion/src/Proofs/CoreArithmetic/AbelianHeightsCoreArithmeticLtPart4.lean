module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic2400
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240
public import Proofs.PolynomialRings.AbelianHeightsMatrix34

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_lt_lem_756 (h_step_hyp_16382 : IsMatrixLinearEqPred1858) (h_step_hyp_47440 : IsMatrixLinearLtPred34)
    (h_step_hyp_35062 : IsMatrixLinearEqPred840) (h_step_hyp_9262 : IsMatrixLinearEqPred1106)
    (h_step_hyp_23834 : IsMatrixLinearLtPred44) (hcomp : ∀ g M : ℕ, IsMvpolyPolyMatrixIffPred14 g M)
    (hfin : ∀ g M : ℕ, IsMatrixAbsLtPred2 g M) (matrix_linear_eq_lem_5150 : ∀ g M : ℕ, IsMatrixHasSumNormLtPred g M)
    (h_step_hyp_50694 : HasSumNormSumStruct) (h_step_hyp_7594 : ∀ g M : ℕ, IsMatrixNeZeroPred12 g M)
    (det_exists_lem_30 : IsSubmoduleAbsSumEqZeroPred) (hmt : ∀ (g M : ℕ) (hM : 0 < M), IsMatrixCoprimeSuppMemPred g M hM)
    (hbt : ∀ g M : ℕ, IsMvpolyPolyEqPred98 g M) :
    (∀ g M : ℕ, IsMvpolyPolySubmoduleLtPred g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyCoprimeIffPred g M hM := by
  have hE : ∀ g M : ℕ, IsMvpolyPolyMatrixLtPred18 g M := fun g M => h_step_hyp_35062 g M (hfin g M) (matrix_linear_eq_lem_5150 g M)
  have hU := h_step_hyp_9262 h_step_hyp_50694
  refine ⟨fun g M => h_step_hyp_16382 g M (hcomp g M) (hfin g M) (hE g M) (hU g) (h_step_hyp_7594 g M) det_exists_lem_30,
    fun g M hM => h_step_hyp_47440 g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (h_step_hyp_7594 g M)
      (h_step_hyp_23834 g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

theorem core_arithmetic_lt_lem_574 (zmodDef_244 : IsWittSubspaceLtPred26)
    (h₁ : IsWittSubspaceNeZeroPred22) (h₂ : IsSumProdEqPred12) (h₃ : IsWittSubspaceExistsPred198)
    (h₄ : IsWittSubspaceEqPred438) (h₅ : IsMvpolyPolyMatrixEqZeroPred14) (h₆ : IsMvpolyPolyMatrixLtPred4)
    (h₇ : IsMvpolyPolyMatrixNeZeroPred6) (hχ : IsMatrixExistsPred114)
    (hU : IsWittSubspaceExistsPred220) :
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ IsMvpolyPolyMatrixExistsPred22 g M hM N₁ := by
  intro g
  obtain ⟨M₁, hM₁, hU'⟩ := hU g
  refine ⟨4 * M₁, by positivity, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, hN₁, hu⟩ := hU' M hM (Dvd.dvd.trans ⟨4, by ring⟩ hdvd)
  exact ⟨N₁, hN₁, zmodDef_244 h₁ h₂ h₃ h₄ h₅ h₆ h₇ hχ g M hM N₁ (Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd) hu⟩

theorem core_arithmetic_prop_lem_2600 (zmodDef_244 : IsPolynomialRingsLtPred136)
    (h_step_hyp_54464 : IsPolynomialRingsExistsPred110)
    (hF : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMvpolyPolyMatrixExistsPred94 g M)
    (h₁ : IsMatrixExistsPred234) (h₂ : IsContExistsPred18)
    (h₃ : IsMvpolyPolyMatrixExistsPred38) (h₄ : MvpolyPolyIdealStruct110) (h₅ : MvpolyPolyIdealStruct84)
    (h₆ : IsPrimeLtPred4) (h₇ : IsMatrixExistsPred126) (h₈ : IsAnalyticMatrixEqPred)
    (h₉ : MvpolyPolyIdealStruct40) (h₁₀ : IsMatrixExistsPred114)
    (hdesc : ∀ g M : ℕ, IsMvpolyPolyMatrixExistsPred44 g M) : IsMvpolyPolyMatrixExistsPred92 :=
  zmodDef_244 (h_step_hyp_54464 hF h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀) hdesc

end Arithmetic2.AbelianHeights
