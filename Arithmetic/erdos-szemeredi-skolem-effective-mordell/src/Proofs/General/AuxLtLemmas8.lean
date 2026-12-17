module
public import Proofs.General.AuxLemmas609
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29
public import Proofs.MvPolynomial.MvpolyPolyMatrix35

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lt_lem_1123 (h_step_14425 : auxDef_13144) (h_step_41935 : auxDef_5402)
    (h_step_30917 : auxDef_6104) (h_step_8140 : auxDef_8022)
    (h_step_21117 : auxDef_8207) (hcomp : ∀ g M : ℕ, mvpolyMatrixComplexDef_48 g M)
    (hfin : ∀ g M : ℕ, matrixDef_340 g M) (aux_sym_4200 : ∀ g M : ℕ, matrixComplexNormDef_6 g M)
    (h_step_44887 : complexNormExpDef_20) (h_step_6662 : ∀ g M : ℕ, matrixDef_299 g M)
    (aux_sym_5181 : submoduleSubfieldComplexDef) (hmt : ∀ (g M : ℕ) (hM : 0 < M), matrixRingHomCoprimeDef_2 g M hM)
    (hbt : ∀ g M : ℕ, mvpolyRingHomComplexDef_5 g M) :
    (∀ g M : ℕ, mvpolySubmoduleComplexDef_8 g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), mvpolyRingHomCoprimeDef g M hM := by
  have hE : ∀ g M : ℕ, mvpolyMatrixComplexDef_43 g M := fun g M => h_step_30917 g M (hfin g M) (aux_sym_4200 g M)
  have hU := h_step_8140 h_step_44887
  refine ⟨fun g M => h_step_14425 g M (hcomp g M) (hfin g M) (hE g M) (hU g) (h_step_6662 g M) aux_sym_5181,
    fun g M hM => h_step_41935 g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (h_step_6662 g M)
      (h_step_21117 g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

theorem aux_lt_lem_847 (aux_sym_6973 : auxDef_6048)
    (h₁ : kaehlerDef_5) (h₂ : algHomSumProdDef_3) (h₃ : numberFieldDef_141)
    (h₄ : numberFieldAlgHomDef_7) (h₅ : numberFieldMvpolyMatrixDef_52) (h₆ : numberFieldMvpolyMatrixDef_15)
    (h₇ : numberFieldMvpolyMatrixDef_26) (hχ : matrixComplexFinsetDef)
    (hU : auxDef_9544) :
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ numberFieldMvpolyMatrixDef_11 g M hM N₁ := by
  intro g
  obtain ⟨M₁, hM₁, hU'⟩ := hU g
  refine ⟨4 * M₁, by positivity, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, hN₁, hu⟩ := hU' M hM (Dvd.dvd.trans ⟨4, by ring⟩ hdvd)
  exact ⟨N₁, hN₁, aux_sym_6973 h₁ h₂ h₃ h₄ h₅ h₆ h₇ hχ g M hM N₁ (Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd) hu⟩

theorem aux_lem_22264 (aux_sym_6973 : auxDef_11644)
    (h_step_48233 : auxDef_3410)
    (hF : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → mvpolyPolyMatrixDef_8 g M)
    (h₁ : matrixComplexOptionDef_14) (h₂ : continuousOptionDef)
    (h₃ : mvpolyMatrixComplexDef_9) (h₄ : mvpolyPolyIdealDef_17) (h₅ : mvpolyPolyIdealDef_14)
    (h₆ : auxDef_6691) (h₇ : matrixComplexDef_109) (h₈ : matrixComplexDef_198)
    (h₉ : mvpolyIdealComplexDef_20) (h₁₀ : matrixComplexFinsetDef)
    (hdesc : ∀ g M : ℕ, mvpolyMatrixComplexDef_16 g M) : mvpolyMatrixComplexDef_35 :=
  aux_sym_6973 (h_step_48233 hF h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀) hdesc

end aux_sym_5167.aux_sym_6953
