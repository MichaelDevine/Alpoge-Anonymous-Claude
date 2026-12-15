import Proofs.AbelianHeights.ProjectiveVarietiesSaturated
import Proofs.AbelianHeights.EffectiveCaseCond2

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase

namespace ProjectiveVarieties.EffectiveCase

def ConvexMeasureNs78 (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * cond_2 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * cond_2 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), IsModel n d a b I → IsMvpolyPolyIdealExistsPred192 I →
      (∀ v ∉ S, GoodReduction n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def Torsion2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → ConvexMeasureNs78 a 0 fun N d r => (2 * r) ^ G (N + d + a)

def IsMvpolyPolyIdealLtPred16 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → ConvexMeasureNs78 a b fun N d r => G (N + d + a + b + r)

end ProjectiveVarieties.EffectiveCase
