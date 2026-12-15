import Proofs.ComplexAnalytic.HyperbolicCompactEventuallyPred2

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic

variable {N : ℕ}

inductive Chain2 (S : Set (Space2 N)) : ℝ → Space2 N → Space2 N → Prop
  | refl (p : Space2 N) (c : ℂ) : c ≠ 0 → Chain2 S 0 p (c • p)
  | step (L : ℝ) (p : Space2 N) (X : ℂ → Space2 N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → Chain2 S L p (X 0) →
        Chain2 S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

def IsPolynomialRingsExistsPred476 (S Δ : Set (Space2 N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, Chain2 S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

def IsMvpolyPolyLtPred36 : Prop := ∀ (N n M e e' : ℕ) (C : Cone N n) (S Δ : Set (Space2 M))
  (a : Fin M → MvPolynomial (Fin N) ℂ) (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ),
  IsClosedNeZeroPred S → IsPolynomialRingsExistsPred476 S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
  (∀ y ∈ C.matrix_linear_nonempty_lem_12, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.matrix_linear_nonempty_lem_12, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.IsDerivLePred x D

def IsPolynomialRingsEqPred266 : Prop := CoreArithmeticStruct482 → IsMvpolyPolyCompactIffPred → IsMvpolyPolyLtPred36

end Arithmetic2.Hyperbolic
