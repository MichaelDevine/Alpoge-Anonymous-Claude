module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs888

open NumberField Module

def IsSchemesCurvesExistsPred110 {K : Type} [Field K] (B O : Set K) : Prop :=
  ∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹

def FinrankSumStruct8 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K), finrank K Ω[K⁄L] = g → IsAbelianHeightsEqPred710 L B →
    ∃ t : Fin g → K, (∀ i, t i ∈ B) ∧ ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧
      KaehlerDifferential.D L K b = ∑ i, c i • KaehlerDifferential.D L K (t i)

def SchemesCurvesStruct220 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B O : Subalgebra (𝓞 L) K), IsAbelianHeightsEqPred710 L B → B ≤ O → IsSchemesCurvesExistsPred110 (B : Set K) O →
    Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def SchemesCurvesNs756 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B : Subalgebra (𝓞 L) K), IsAbelianHeightsEqPred710 L B → IsNoetherianRing B ∧ IsIntegrallyClosed B

def SchemesCurvesStruct82 : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B →
  IsIntegrallyClosed B → IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    IsSchemesCurvesExistsPred110 (B : Set K) O ∧ x ∉ O

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs888
