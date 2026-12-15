import Proofs.AbelianHeights.BirationalCaseFunctionField

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase ProjectiveVarieties.BirationalCase

namespace ProjectiveVarieties.AbelianHeightsNs558

def PolynomialRingsNs966 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), ArtinGaloisNs20 n d S I → ∃ (L R : Type) (_ : Field L) (_ : NumberField L)
    (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsFunctionField (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * cond_2 S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond_2 S) ∧
    ∀ I, ArtinGaloisNs20 n d S I → ∃ J ∈ T, Birational K I J

def IsMvpolyPolyIdealLtPred : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (I : Ideal (MvPolynomial (Fin N) K)), 0 < a → 0 < b → IsModel n d a b I →
    (∀ v ∉ S, GoodReduction n d a b (v.valuation K).valuationSubring I) → ArtinGaloisNs20 n d S I

end ProjectiveVarieties.AbelianHeightsNs558
