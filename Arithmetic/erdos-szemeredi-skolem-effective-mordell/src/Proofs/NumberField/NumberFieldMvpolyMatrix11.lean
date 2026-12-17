module
public import Proofs.NumberField.NumberFieldMod3
public import Proofs.Measure.MeasureNumberFieldKaehler

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

def numberFieldMvpolyMatrixDef_35 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∀ w, m.intermediateFieldNumberFieldIdealDef w ≠ ⊥

def numberFieldMvpolyMatrixDef_48 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∃ h : ℝ, m.ringHomComplexLogDef = (h : EReal)

def numberFieldDef_96 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g),
    m.AuxNs315 → (∀ w, m.intermediateFieldNumberFieldIdealDef w ≠ ⊥) →
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.intermediateFieldNumberFieldIdealDef w ≤ (normalizedLogAbs_2 w w c : EReal)) →
    (Function.support m.intermediateFieldNumberFieldIdealDef).Finite → ∃ h : ℝ, m.ringHomComplexLogDef = (h : EReal)

theorem aux_lem_20441 (hB : numberFieldMvpolyMatrixDef_53) (h_step_29472 : numberFieldMvpolyMatrixDef_35)
    (hH : numberFieldDef_96) : numberFieldMvpolyMatrixDef_48 := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hB g
  obtain ⟨M₂, hM₂, hC⟩ := h_step_29472 g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  obtain ⟨hc, hfin⟩ := hA M hM d₁ τ hτ L i y hy hζ hD F ρ hρ m hm
  exact hH g L _ m hm (hC M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm) hc hfin

theorem aux_lem_11238 (h_step_55697 : matrixComplexDef_61) (h₃ : auxDef_1127)
    (h₄ : auxDef_9290) (h₆ : auxDef_14165) (h₇ : auxDef_12708)
    (h₈ : ∀ g, @numberFieldDef_234 g) (h₉ : ∀ g, @numberFieldDef_33 g) (hAn : matrixComplexDef_198)
    (h_step_1423 : measureComplexDef_3) (h_step_877 : matrixDetComplexDef_26) (h_step_18518 : mvpolyMatrixRingHomDef_4)
    (h_step_23585 : numberFieldMvpolyMatrixDef_46) (h_step_46249 : measureNumberFieldMvpolyDef_2) (h_step_31251 : numberFieldMvpolyMatrixDef_22)
    (h_step_46407 : auxDef_8571) (h_step_50802 : auxDef_6328) (h_step_42125 : auxDef_14210)
    (h_step_22957 : auxDef_11464) (h_step_42791 : auxDef_4285)
    (h_step_18378 : auxDef_5299) (h_step_53547 : auxDef_7686)
    (h_step_16022 : numberFieldMvpolyMatrixDef_14) (h₁₁ : ∀ g, @auxDef_4365 g)
    (h_step_29472 : numberFieldMvpolyMatrixDef_35) (hH : numberFieldDef_96) : numberFieldMvpolyMatrixDef_48 :=
  aux_lem_20441
    (aux_lem_7347
      (aux_lem_2513 h_step_55697 h₃ h₄
        (aux_lem_18242 h_step_55697 hAn h_step_1423 h_step_877 h_step_18518 h_step_23585 h_step_46249 h_step_31251 h_step_46407 h_step_50802
          h_step_42125 h_step_22957 h_step_42791 h_step_18378 h_step_53547) h₆ h₇ h₈ h₉)
      h_step_16022 h₁₁)
    h_step_29472 hH

end aux_sym_5167.aux_sym_6953
