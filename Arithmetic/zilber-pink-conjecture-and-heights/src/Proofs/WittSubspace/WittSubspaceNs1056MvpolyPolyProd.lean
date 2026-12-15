import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceNs170
import Proofs.WittSubspace.WittSubspaceNs1056WittMvpolyPoly

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (IsWittSubmoduleWittLePred2 IsSubmoduleAbsWittExistsPred wittSubspaceDef_772 wittSubspaceDef_568 wittSubspaceDef_852 wittSubspaceDef_242 IsCoeffNatDegTotDegLePred IsCardLePred44)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (PolynomialRingsNs1116 WittSubspaceNs864 MatrixLinearNs1148 WittSubspaceNs294 primeDef_202 wittMvpolyPolyDef_10)
open Arithmetic2.WittSubspaceNs82 (MvpolyPolyInjStruct)
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def mvpolyPolyProdDef_18 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (CoreArithmeticNs2806 r) K := ∏ j, X (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ (ex r j - 1)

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
          IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (4 * wittMvpolyPolyDef_10 q r s l m κ : ℝ)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
