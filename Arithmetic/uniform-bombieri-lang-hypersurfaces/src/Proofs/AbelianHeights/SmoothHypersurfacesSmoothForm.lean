import Mathlib

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace SmoothHypersurfaces

def IsSmoothForm {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin n → k), eval₂ φ x F = 0 → (∀ i, eval₂ φ x (pderiv i F) = 0) → x = 0

def subst {A : Type} [CommRing A] {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) A := aeval (fun i => ∑ j, C (g i j) * X j) F

def IsPolynomialRingsExistsPred12 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite → ∃ T : Set (MvPolynomial (Fin n) (S.integer K)), T.Finite ∧
    ∀ F : MvPolynomial (Fin n) (S.integer K), F.IsHomogeneous d → IsSmoothForm F →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) (S.integer K), F = subst g.val F₀

def IsMvpolyPolyPrimeSpectrumExistsPred : Prop := ∀ (n d r : ℕ), 3 ≤ d → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (F : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)), F.IsHomogeneous d → IsSmoothForm F →
      ∃ g : GL (Fin n) K, ∀ α, Height.logHeight₁ ((subst g.val (map (algebraMap _ K) F)).coeff α) ≤
        C * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|)

def MatrixLinearNs1456 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∃ c κ : ℕ, ∀ (F : MvPolynomial (Fin n) ℤ) (D : ℤ),
  F.IsHomogeneous d → D ≠ 0 → (∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) ℤ) * X i ^ N ∈
    Ideal.span (insert F (Set.range fun j => pderiv j F))) →
    ∃ g : GL (Fin n) ℤ, ∀ α, |(subst g.val F).coeff α| ≤ c * |D| ^ κ

def IsDisc {n : ℕ} (d : ℕ) (Φ : ℂ → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ α, DifferentiableOn ℂ (fun t => (Φ t).coeff α) (Metric.ball 0 1)) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (Φ t).IsHomogeneous d ∧ IsSmoothForm (Φ t)

inductive Chain2 {n : ℕ} (d : ℕ) (F : MvPolynomial (Fin n) ℂ) : ℝ → MvPolynomial (Fin n) ℂ → Prop
  | refl : Chain2 d F 0 F
  | move (L : ℝ) (G : MvPolynomial (Fin n) ℂ) (g : GL (Fin n) ℂ) : Chain2 d F L G → Chain2 d F L (subst g.val G)
  | step (L : ℝ) (Φ : ℂ → MvPolynomial (Fin n) ℂ) (a : ℂ) : IsDisc d Φ → ‖a‖ < 1 → Chain2 d F L (Φ 0) →
      Chain2 d F (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (Φ a)

def Hyperbolic : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ F G : MvPolynomial (Fin n) ℂ,
  (∀ ε > (0 : ℝ), ∃ L < ε, Chain2 d F L G) → ∃ g : GL (Fin n) ℂ, G = subst g.val F

end SmoothHypersurfaces
