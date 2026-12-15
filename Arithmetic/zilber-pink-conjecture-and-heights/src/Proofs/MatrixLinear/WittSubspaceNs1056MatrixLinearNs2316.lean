module
public import Proofs.WittSubspace.WittSubspaceNs1056ArtinGaloisNs2116

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def MatrixLinearNs2316 : Prop := ArtinGaloisNs2116 → WittSubspaceNs1074 → PolynomialRingsNs166 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → IsCardLePred44 d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : SchemesCurvesNs564 p (MatrixLinearNs370.AlgClosureLoc6 p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) → ∀ j < d,
    IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) _ (IsMvpolyPolyProdLePred (MatrixLinearNs370.AlgClosureLoc6 p) d r (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) h δ (j + 1)) ∈
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
          {(∏ i, IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X (CoreArithmeticNs2806.coreArithmeticDef_472, i))) ^ absDef_218 d q s l m κ (j + 1)} ⊔
        submoduleDef_148 p (MatrixLinearNs370.AlgClosureLoc6 p) d r m k (L.primePrimeDef r (wittSubspaceDef_242 q m)) ⊔
        Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
          {IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) _ (IsMvpolyPolyProdLePred (MatrixLinearNs370.AlgClosureLoc6 p) d r (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) h δ j)}) *
      IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) _ 1 ((IsCardLePred44 d q r s l m κ / 2 : ℕ) : ℝ)

def MatrixLinearNs284 : Prop :=
  ∀ (q s l m κ d r : ℕ), 1 ≤ d → 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ), (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) →
    ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
      IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (IsMvpolyPolyProdLePred K d r (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) h δ j) ∈
              IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K 1 (IsCardLePred44 d q r s l m κ : ℝ) ∧
        IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (IsMvpolyPolyProdLePred K d r (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) h δ j) ∈
          IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K (fun x => τ x.1) (absDef_528 d q r s l m κ τ j)

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
