import Proofs.AbelianHeights.EffectiveCaseConvexMeasureNs78

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase

namespace ProjectiveVarieties.SmoothCase

variable {N : ℕ} {A : Type} [CommRing A]

structure IsSmooth (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ IsSaturated (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  smooth : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent_2 I φ x

def IsMvpolyPolyExistsPred292 (n : ℕ) {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ g : GL (Fin N) K, IsSmooth n ((move g I).comap (map O.subtype))

def ConvexMeasureNs78 (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * cond_2 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * cond_2 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), IsModel n d a b I → IsMvpolyPolyIdealExistsPred192 I →
      (∀ v ∉ S, IsMvpolyPolyExistsPred292 n (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def Torsion2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → ConvexMeasureNs78 a 0 fun N d r => (2 * r) ^ G (N + d + a)

def IsMvpolyPolyIdealLtPred16 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → ConvexMeasureNs78 a b fun N d r => G (N + d + a + b + r)

end ProjectiveVarieties.SmoothCase
