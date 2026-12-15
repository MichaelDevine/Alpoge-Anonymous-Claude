module
public import Proofs.ArtinGalois.PolynomialRingsNs1300MvpolyPolyStruct236
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

namespace Corollaries.PolynomialRingsNs1300

open AbcStatement MvPolynomial

def IsMvpolyPolyExistsPred108 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothForm F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def IsMvpolyPolyExistsPred260 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 2 * n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N →
    IsSmoothForm F → ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ¬ F ∣ G ∧ ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 →
        IsPrimeDvdPred22 (eval x F) → eval x G = 0

def IsPolynomialRingsEqPred1434 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyExistsPred108

def IsPolynomialRingsEqPred546 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyExistsPred260

def IsPolynomialRingsEqPred188 : Prop := IsMvpolyPolyAbsExistsPred2 → IsMvpolyPolyExistsPred108

def IsPolynomialRingsEqPred1624 : Prop := IsMvpolyPolyAbsExistsPred2 → IsMvpolyPolyExistsPred260

end Corollaries.PolynomialRingsNs1300
