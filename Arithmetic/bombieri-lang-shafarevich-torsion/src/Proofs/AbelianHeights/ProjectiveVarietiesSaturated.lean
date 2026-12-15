import Proofs.AbelianHeights.SmoothHypersurfacesSmoothForm

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace ProjectiveVarieties

variable {N : ℕ} {A : Type} [CommRing A]

def IsSaturated (I : Ideal (MvPolynomial (Fin N) A)) (f : MvPolynomial (Fin N) A) : Prop := ∀ l, ∃ e : ℕ, X l ^ e * f ∈ I

def tangent_2 (I : Ideal (MvPolynomial (Fin N) A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Set (Fin N → k) :=
  {w | ∀ f ∈ I, ∑ i, eval₂ φ x (pderiv i f) * w i = 0}

def WittSubspaceNs614 (n a b e : ℕ) (I : Ideal (MvPolynomial (Fin N) A))
    (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → MvPolynomial (Fin N) A) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
      ∃ (w : Fin (n + 1) → Fin N → k) (c : k), LinearIndependent k w ∧
        (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent_2 I φ x ∧ c ≠ 0 ∧
        ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

structure IsModel (n d a b : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  cut : ∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ IsSaturated (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  canonical : ∃ e γ, WittSubspaceNs614 n a b e I γ

def IsMvpolyPolyIdealExistsPred192 (I : Ideal (MvPolynomial (Fin N) A)) : Prop := ∀ (e : ℕ) (g : Fin N → MvPolynomial (Fin N) A),
  (∀ l, (g l).IsHomogeneous (e + 1)) → (∀ l l', X l' ^ e * g l - X l ^ e * g l' ∈ I) →
    ∃ f : MvPolynomial (Fin N) A, f.IsHomogeneous 1 ∧ ∀ l, g l - X l ^ e * f ∈ I

def move (g : GL (Fin N) A) (I : Ideal (MvPolynomial (Fin N) A)) : Ideal (MvPolynomial (Fin N) A) :=
  Ideal.span (SmoothHypersurfaces.subst g.val '' I)

def GoodReduction (n d a b : ℕ) {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (MvPolynomial (Fin N) K)) :
    Prop := ∃ g : GL (Fin N) K, IsModel n d a b ((move g I).comap (map O.subtype))

def ArtinGaloisNs1736 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    ∀ I : Ideal (MvPolynomial (Fin N) K), IsModel n d a b I → IsMvpolyPolyIdealExistsPred192 I →
      (∀ v ∉ S, GoodReduction n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def Szpiro (a b : ℕ) : Prop := ∀ N n d r : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)), IsModel n d a b I →
    IsMvpolyPolyIdealExistsPred192 I → (∀ v ∉ S, GoodReduction n d a b (v.valuation K).valuationSubring I) →
      ∃ (g : GL (Fin N) K) (G : Set (MvPolynomial (Fin N) K)), (∀ f, f ∈ move g I ↔ IsSaturated (Ideal.span G) f) ∧
        ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
          c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|)

def IsAbelianHeightsEqPred2 : Prop := ArtinGaloisNs1736 1 0 ∧ Szpiro 1 0

def Torsion2 : Prop := ∀ a, 0 < a → ArtinGaloisNs1736 a 0 ∧ Szpiro a 0

def IsMvpolyPolyIdealLtPred16 : Prop := ∀ a b, 0 < a → 0 < b → ArtinGaloisNs1736 a b ∧ Szpiro a b

end ProjectiveVarieties
