module
public import Proofs.WittSubspace.WittSubspaceNs1056Prime202
public import Proofs.WittSubspace.WittSubspaceNs1056ArtinGaloisNs2116
public import Proofs.PolynomialRings.WittSubspaceNs82MvpolyPolyProd

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

def wittMvpolyPolyDef_10 (q r s l m κ : ℕ) : ℕ := IsCardLePred44 1 q r s l m κ / 16

def wittMvpolyPolyDef_60 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K) :=
  mvpolyPolyAbsDef_2 (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def WittSubspaceMiscNs : Prop := PolynomialRingsNs1116 → WittSubspaceNs864 → WittSubspaceNs154 → WittSubspaceNs164 → MatrixLinearNs1148 → PolynomialRingsNs1606 →
  MvpolyPolyInjStruct →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (N₀ : ℕ),
    P ∈ IsWittSubmoduleWittLePred2 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀ →
    ∃ ArtinGaloisNs1088 : CoreArithmeticNs16 K (matrixLinearDef_134 r m),
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m * ev K _ (wittMvpolyPolyDef_36 p K r m) P -
          mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 ∈
        submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) *
          IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (wittMvpolyPolyDef_10 q r s l m κ : ℝ) ∧
      ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (wittMvpolyPolyDef_10 q r s l m κ : ℝ) ∧
      ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
        ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ
          ((wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta)

def WittSubspaceFreeNs : Prop := PolynomialRingsNs1116 → WittSubspaceNs864 → WittSubspaceNs154 → WittSubspaceNs164 → WittSubspaceNs798 → MvpolyPolyInjStruct →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (N₀ : ℕ),
    P ∈ IsWittSubmoduleWittLePred2 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀ →
    ev K _ (wittMvpolyPolyDef_36 p K r m) P ∈
      (Submodule.span K {IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ wittSubspaceDef_852 s l m} ⊔
          submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M)) *
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (wittMvpolyPolyDef_10 q r s l m κ : ℝ)

def WittSubspaceRelationsNs : Prop := WittSubspaceNs294 → WittSubspaceMiscNs → WittSubspaceFreeNs → ArtinGaloisNs2116 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    IsPolynomialRingsExistsPred102 p _ K h ∈ IsSubmoduleAbsWittExistsPred p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (ArtinGaloisNs1088 A : Fin n → CoreArithmeticNs16 K (matrixLinearDef_134 r m)),
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
            IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) -
          ∑ j, mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 j * A j ∈
        submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) *
          IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (2 * wittMvpolyPolyDef_10 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 κ ∧ ArtinGaloisNs1088 j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (2 * wittMvpolyPolyDef_10 q r s l m κ : ℝ) ∧
        (∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
          ArtinGaloisNs1088 j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ
            ((wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta)) ∧
        ArtinGaloisNs1088 j ∈ (Submodule.span K {mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead ^ wittSubspaceDef_852 s l m} ⊔
            submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M)) *
          IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (2 * wittMvpolyPolyDef_10 q r s l m κ : ℝ)

def IsMvpolyPolyPrimeLePred58 : Prop := WittSubspaceRelationsNs → WittSubspaceNs294 → WittSubspaceMiscNs → WittSubspaceFreeNs → ArtinGaloisNs2116 → WittSubspaceNs1074 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : SchemesCurvesNs564 p (MatrixLinearNs370.AlgClosureLoc6 p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (h i) ∈
        IsSubmoduleAbsWittExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
    IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) _ (IsMvpolyPolyProdLePred (MatrixLinearNs370.AlgClosureLoc6 p) d r (wittSubspaceDef_772 q s l m) (absDef_218 d q s l m κ) h δ 0) ∈
      (submoduleWittMvpolyDef_10 p (MatrixLinearNs370.AlgClosureLoc6 p) d r m k (L.primePrimeDef r (wittSubspaceDef_242 q m)) τ (absDef_528 d q r s l m κ τ)
          (absDef_218 d q s l m κ) 1 ⊔
        submoduleDef_148 p (MatrixLinearNs370.AlgClosureLoc6 p) d r m k (L.primePrimeDef r (wittSubspaceDef_242 q m))) *
      IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) _ 1 ((IsCardLePred44 d q r s l m κ / 2 : ℕ) : ℝ)

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
