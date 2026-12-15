module
public import Proofs.CoreArithmetic.PolynomialRingsNs1300InjNcardAbs
public import Proofs.ArtinGalois.PolynomialRingsNs1300ArtinGalois1076
public import Proofs.PolynomialRings.PolynomialRingsNs1300MvpolyPolyExists

@[expose] public section

namespace Corollaries.PolynomialRingsNs1300

open Polynomial AbcStatement

def IsSumExistsPred94 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D → (∀ i, a i ≠ 0) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def IsNatDegExistsPred : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def IsMvpolyPolyExistsPred122 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothForm F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, (MvPolynomial.eval x F = 1 ∨ MvPolynomial.eval x F = -1) →
        MvPolynomial.eval x G = 0

def IsPolynomialRingsEqPred910 : Prop := IsInjNcardAbsExistsPred → IsSumExistsPred94

def IsPolynomialRingsEqPred1192 : Prop := Corollaries.IsSeparableExistsPred14 → IsNatDegExistsPred

def IsPolynomialRingsEqPred878 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyExistsPred122

end Corollaries.PolynomialRingsNs1300
