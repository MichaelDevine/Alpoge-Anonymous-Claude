import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyStruct418Part2
import Proofs.PolynomialRings.WittSubspaceNs82WittSubspace336

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def mvpolyPolyAbsDef_48 (r : ℕ) : WittSubspaceNs82.CoreArithmeticNs2806 r → MvpolyPolyStruct418 r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def mvpolyPolyAbsDef_64 (r : ℕ) : ℕ → MvpolyPolyStruct418 r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def mvpolyPolyAbsDef_62 (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => wittSubspaceDef_852 s l m
  | _ + 1 => absDef_218 1 q s l m κ 1

def mvpolyPolyProdDef_22 {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def IsPrimeInjCoeffExistsPred : Prop :=
  ∀ q s l m κ r k : ℕ, IsWittMvpolyPolyExistsPred10 q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l →
      IsCardLePred44 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittSubspaceNs46 p) (θ : Fin q → WittSubspaceNs46 p) (s₀ n₀ M : WittSubspaceNs46 p),
        IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : MvpolyPolyStruct418 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyStruct418 r => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (.inl 0) ^ E) ∈
        submoduleMvpolyPolyDef_8 p (m + 1) k (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) (mvpolyPolyProdDef_22 g₀ θ) s₀ n₀ M) (mvpolyPolyAbsDef_64 r)
          (mvpolyPolyAbsDef_62 q s l m κ) τ (absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r)) 2

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
