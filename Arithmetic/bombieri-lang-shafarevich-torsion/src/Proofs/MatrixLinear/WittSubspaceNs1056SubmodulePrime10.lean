import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyProd
import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyAbs

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (IsSubmoduleAbsWittExistsPred wittSubspaceDef_772 wittSubspaceDef_242 IsCardLePred44 absDef_528)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (WittSubspaceNs294)

def submodulePrimeDef_10 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : WittSubspaceNs46 p) (θ : Fin n → WittSubspaceNs46 p) (s₀ n₀ M : WittSubspaceNs46 p)
    (τ : CoreArithmeticNs2806 r → ℝ) : ℕ → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)) :=
  submoduleMvpolyPolyDef_8 p (m + 1) k (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) (mvpolyPolyProdDef_22 g₀ θ) s₀ n₀ M) (mvpolyPolyAbsDef_64 r) (mvpolyPolyAbsDef_62 q s l m κ) τ
    (absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r))

def PolynomialRingsNs470 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 → h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (CoreArithmeticNs2806 r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X CoreArithmeticNs2806.coreArithmeticDef_472 ^ δ = aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h * Q₁ + X CoreArithmeticNs2806.coreArithmeticDef_472 ^ G * Q₂ +
        (X CoreArithmeticNs2806.wittSubspaceDef_140 * X CoreArithmeticNs2806.coreArithmeticDef_472 + X CoreArithmeticNs2806.wittSubspaceDef_288 * X CoreArithmeticNs2806.mvpolyPolyDerivDef - C c) * Q₃

def IsMvpolyPolyPrimeLePred58 : Prop := WittSubspaceNs294 → WittSubspaceMiscNs → WittSubspaceFreeNs → ArtinGaloisNs2116 → WittSubspaceRelationsNs →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittSubspaceNs46 p) (θ : Fin q → WittSubspaceNs46 p) (s₀ n₀ M : WittSubspaceNs46 p), IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) h ∈ IsSubmoduleAbsWittExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p) m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m * aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) ∈
      (submodulePrimeDef_10 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submoduleDef_232 p (MatrixLinearNs370.AlgClosureLoc6 p) r m k (wittMvpolyPolyDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M)) *
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((IsCardLePred44 1 q r s l m κ / 2 : ℕ) : ℝ)

def MatrixLinearNs1726 : Prop := ArtinGaloisNs2116 → PolynomialRingsNs470 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittSubspaceNs46 p) (θ : Fin q → WittSubspaceNs46 p) (s₀ n₀ M : WittSubspaceNs46 p), IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ (wittSubspaceDef_772 q s l m + δ)) ∈
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472) ^ mvpolyPolyAbsDef_62 q s l m κ 1} ⊔
        submoduleDef_232 p (MatrixLinearNs370.AlgClosureLoc6 p) r m k (wittMvpolyPolyDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
          {IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m * aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h)}) *
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((IsCardLePred44 1 q r s l m κ / 2 : ℕ) : ℝ)

def PolynomialRingsNs1050 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (δ : ℕ), δ ≤ κ →
    ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ (wittSubspaceDef_772 q s l m + δ)) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (IsCardLePred44 1 q r s l m κ : ℝ) ∧
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ (wittSubspaceDef_772 q s l m + δ)) ∈
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ (absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r) 1)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
