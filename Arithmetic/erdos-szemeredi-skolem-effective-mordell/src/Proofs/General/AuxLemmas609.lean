module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_20045 (h_step_46701 : ringHomComplexDef_72)
    (hdesc : ∀ g M : ℕ, mvpolySubmoduleComplexDef_8 g M)
    (h_step_23765 : ∀ (g M : ℕ) (hM : 0 < M), mvpolyRingHomCoprimeDef g M hM)
    (h_step_3868 : auxDef_13873) (h_step_36725 : auxDef_7404)
    (hB : complexFinsetEvalDef) (hχ : matrixComplexFinsetDef) (hT : coprimeFinsetDef)
    (aux_sym_6589 : auxDef_5155) (h_step_44515 : matrixComplexDef_125) (aux_sym_9897 : normDef_21)
    (h_step_22105 : auxDef_1760) (hhom : mvpolyMatrixComplexDef_42)
    (hprime : matrixRingHomComplexDef_2) (h_step_25375 : mvpolyMatrixRingHomDef_27) (h_step_9312 : mvpolyIdealComplexDef_52)
    (h_step_12754 : mvpolyIdealRingHomDef_21) (aux_sym_6647 : auxDef_1606) : auxDef_13945 := by
  intro g
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun M hM _ => aux_sym_6647 M hM⟩
  obtain ⟨M₁, hM₁, h₁⟩ := h_step_36725 hB hχ hT aux_sym_6589 h_step_44515 aux_sym_9897 g
  refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
  have h_step_38452 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h_step_38452
  exact h_step_22105 hhom hprime h_step_25375 h_step_9312 h_step_12754 g M hM hg h2 h_step_38452
    (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
      (h_step_3868 h_step_46701 g M hM (hdesc g M) (h_step_23765 g M hM)))

theorem aux_lem_22900 (h_step_31185 : auxDef_4779)
    (hcyc : ringHomCoprimeComplexDef) (hbij : coprimeDef_21) (aux_sym_9897 : normDef_21)
    (hrefl : matrixRingHomComplexDef_14) (h_step_17727 : auxDef_5070) (aux_sym_9549 : numberFieldRingHomComplexDef)
    (hconj : auxDef_13945)
    (hN : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → numberFieldMvpolyMatrixDef_42 g M hM)
    (hB : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ numberFieldMvpolyMatrixDef_11 g M hM N₁) : auxDef_11304 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hconj g
  obtain ⟨M₂, hM₂, h₂⟩ := hN g
  obtain ⟨M₃, h_step_10582, h₃⟩ := hB g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨N₁, hN₁, hb⟩ := h₃ M hM d₃
  exact ⟨N₁, hN₁, h_step_31185 hcyc hbij aux_sym_9897 hrefl g M hM N₁ (h_step_17727 hcyc aux_sym_9549 g M hM (h₁ M hM d₁))
    (h₂ M hM d₂) hb⟩

end aux_sym_5167.aux_sym_6953
