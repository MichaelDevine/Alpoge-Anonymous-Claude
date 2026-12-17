module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

theorem aux_lem_2513 (h₂ : matrixComplexDef_61) (h₃ : auxDef_1127)
    (h₄ : auxDef_9290) (h₅ : numberFieldMvpolyMatrixDef_55) (h₆ : auxDef_14165) (h₇ : auxDef_12708)
    (h₈ : ∀ g, @numberFieldDef_234 g) (h₉ : ∀ g, @numberFieldDef_33 g) : numberFieldMvpolyMatrixDef_36 := by
  have hnz := h₃ h₂
  have hlc := h₇ (h₄ hnz) (h₆ hnz h₅)
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hlc g
  refine ⟨M₁, hM₁, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  exact h₉ g L _ m (h₈ g L _ m (hA M hM hdvd τ hτ L i y hy F ρ hρ m hm))

theorem aux_lem_7347 (hA : numberFieldMvpolyMatrixDef_36) (h₁₀ : numberFieldMvpolyMatrixDef_14)
    (h₁₁ : ∀ g, @auxDef_4365 g) : numberFieldMvpolyMatrixDef_53 := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hA g
  obtain ⟨M₂, hM₂, hB⟩ := h₁₀ g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  have hc := hA M hM d₁ τ hτ L i y hy F ρ hρ m hm
  exact ⟨hc, h₁₁ g L _ m hc (hB M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm)⟩

end aux_sym_5167.aux_sym_6953
