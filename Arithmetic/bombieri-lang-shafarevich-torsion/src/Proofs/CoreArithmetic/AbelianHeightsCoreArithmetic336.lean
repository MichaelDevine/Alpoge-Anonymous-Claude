module
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

theorem core_arithmetic_prop_lem_336 (h₂ : IsMatrixExistsPred62) (h₃ : IsAbelianHeightsEqPred82)
    (h₄ : IsAbelianHeightsEqPred776) (h₅ : IsMvpolyPolyMatrixExistsPred152) (h₆ : IsAbelianHeightsEqPred1188) (h₇ : IsAbelianHeightsEqPred1046)
    (h₈ : ∀ g, @AbelianHeightsStruct234 g) (h₉ : ∀ g, @PrimeSpectrumStruct6 g) : IsMvpolyPolyMatrixExistsPred100 := by
  have hnz := h₃ h₂
  have hlc := h₇ (h₄ hnz) (h₆ hnz h₅)
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hlc g
  refine ⟨M₁, hM₁, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  exact h₉ g L _ m (h₈ g L _ m (hA M hM hdvd τ hτ L i y hy F ρ hρ m hm))

theorem core_arithmetic_prop_lem_860 (hA : IsMvpolyPolyMatrixExistsPred100) (h₁₀ : IsMvpolyPolyMatrixExistsPred30)
    (h₁₁ : ∀ g, @SuppStruct4 g) : IsMvpolyPolyMatrixExistsPred140 := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hA g
  obtain ⟨M₂, hM₂, hB⟩ := h₁₀ g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  have hc := hA M hM d₁ τ hτ L i y hy F ρ hρ m hm
  exact ⟨hc, h₁₁ g L _ m hc (hB M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm)⟩

end Arithmetic2.AbelianHeights
