module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightExists

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def FinrankCardStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Set F), IntermediateField.adjoin ℚ S = ⊤ →
    ∃ T : Finset F, (T : Set F) ⊆ S ∧ T.card ≤ finrank ℚ F ∧ IntermediateField.adjoin ℚ (T : Set F) = ⊤

def CombinatoricsGraphNs52 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (L : Finset (Fin n → K)), (∀ l ∈ L, l ≠ 0) → L.card ≤ N →
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ N) ∧ ∀ l ∈ L, ∑ i, (c i : K) * l i ≠ 0

def ArtinGaloisStruct260 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (θ : F), (∀ σ τ : F →ₐ[ℚ] ℂ, σ θ = τ θ → σ = τ) →
    IntermediateField.adjoin ℚ {θ} = ⊤

def CombinatoricsGraphNs1090 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Finset F), IntermediateField.adjoin ℚ (T : Set F) = ⊤ →
    ∃ c : F → ℕ, (∀ t, c t ≤ finrank ℚ F ^ 2) ∧ IntermediateField.adjoin ℚ {∑ t ∈ T, (c t : F) * t} = ⊤

def ArtinGaloisNs1438 : Prop := CombinatoricsGraphNs52 → ArtinGaloisStruct260 → CombinatoricsGraphNs1090

def DiscrFinrankAbsStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F), IsIntegral ℤ α → IntermediateField.adjoin ℚ {α} = ⊤ →
    |(discr F : ℝ)| ≤ |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)|

def WittSubspaceNs688 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F),
    log |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)| ≤
      2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ α + (finrank ℚ F : ℝ) ^ 2 * log 2

def ArtinGaloisNs440 : Prop := FinrankCardStruct8 → CombinatoricsGraphNs1090 → DiscrFinrankAbsStruct8 → WittSubspaceNs688 → CombinatoricsGraphNs18

end Arithmetic2.PolynomialRingsNs518
