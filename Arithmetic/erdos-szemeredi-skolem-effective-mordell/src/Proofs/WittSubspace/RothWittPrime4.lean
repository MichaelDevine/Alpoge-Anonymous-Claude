module
public import Proofs.WittSubspace.Arithmetic2ArtinGalois
public import Proofs.PolynomialRings.RothPolynomialRingsEqPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

abbrev wittPrimeDef_4 : Fin 2 → ℕ := fun _ => 2

def wittMvpolyPolyDef_68 (a b : ℕ) : Fin 2 → ℝ := ![(a : ℝ), (b : ℝ)]

def wittMvpolyPolyDef_52 (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) wittPrimeDef_4) :=
  aeval (threeSiteGhzOrWittVar p wittPrimeDef_4 (MatrixLinearNs370.AlgClosureLoc6 p)) Φ

def IsMvpolyPolyLogExistsPred24 : Prop :=
  ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), Data2 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ artinGaloisDef D ≤ 8 * δ * (Real.log (max 1 (PolynomialRingsNs2010 Φ)) + δ) ∧
  ∀ ν : ℕ, 1 ≤ ν → ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → (δ + ν + 2) ^ 5 < p →
  ∀ x : Fin 2 → ℤ, ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) wittPrimeDef_4) (e : ℝ),
    e ≤ Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1 ∧
    Q ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (MatrixLinearNs370.AlgClosureLoc6 p) (wittMvpolyPolyDef_68 a b) e ∧
    ev (MatrixLinearNs370.AlgClosureLoc6 p) wittPrimeDef_4 (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) x) Q ≠ 0 ∧
    ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) wittPrimeDef_4), K ≤ (δ + ν + 2) ^ 3 ∧
      (∀ j, A j ∈ IsSubmoduleAbsLePred p wittPrimeDef_4 (MatrixLinearNs370.AlgClosureLoc6 p) (wittMvpolyPolyDef_68 a b) (e + wittMvpolyPolyDef_68 a b i * K - δ * ν)) ∧
      IsPolynomialRingsExistsPred102 p wittPrimeDef_4 (MatrixLinearNs370.AlgClosureLoc6 p) (X i) ^ K * Q = ∑ j ∈ Finset.range (ν + 1),
        (wittMvpolyPolyDef_52 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPolyDef_52 p Φ).coeff 1 ^ j * A j

end Arithmetic2.Roth
