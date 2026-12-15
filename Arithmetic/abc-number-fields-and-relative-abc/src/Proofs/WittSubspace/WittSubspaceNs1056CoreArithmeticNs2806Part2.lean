import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyStruct418Part2
import Proofs.WittSubspace.WittSubspaceNs1056MatrixLinear134
import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyAbsPart2
import Proofs.MatrixLinear.AMatrixLinearLePart3

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

abbrev CoreArithmeticNs2806 (r : ℕ) : Type := MvpolyPolyStruct418 r

namespace CoreArithmeticNs2806
variable {r : ℕ}
abbrev coreArithmeticDef_472 : CoreArithmeticNs2806 r := .inl 0
abbrev mvpolyPolyDerivDef : CoreArithmeticNs2806 r := .inl 1
abbrev beta : CoreArithmeticNs2806 r := .inl 2
abbrev matrix_linear_prop_of_matrix_lem : CoreArithmeticNs2806 r := .inl 3
abbrev zeta : CoreArithmeticNs2806 r := .inl 4
abbrev wittSubspaceDef_12 : CoreArithmeticNs2806 r := .inl 5
abbrev IsCombinatoricsGraphLtPred14 : CoreArithmeticNs2806 r := .inl 6
abbrev lead : CoreArithmeticNs2806 r := .inl 7
abbrev wittSubspaceDef_140 : CoreArithmeticNs2806 r := .inl 8
abbrev wittSubspaceDef_288 : CoreArithmeticNs2806 r := .inl 9
abbrev poly_tot_deg_mem_of_mvpoly_lem (j : Fin (r ^ 2 + 1)) : CoreArithmeticNs2806 r := .inr j
end CoreArithmeticNs2806

abbrev matrixLinearDef_134 (r m : ℕ) : CoreArithmeticNs2806 r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def matrixLinearDef_780 (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    ArtinGaloisNs1088 p (Fin 5) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (ρ j)

def submoduleDef_232 (k : ℕ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    Submodule K (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  submoduleAbsDef_20 p K (m + 1) k (matrixLinearDef_780 p K r m ρ)

def mvpolyPolyDef_868 (y : CoreArithmeticNs2806 r) : CoreArithmeticNs16 K (matrixLinearDef_134 r m) := IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X y)

def wittMvpolyPolyDef_36 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  ![threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef]

def wittMvpolyPolyDef_60 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K) :=
  mvpolyPolyMvpolyDef_270 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def wittWittMvpolyDef_4 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (wittMvpolyPolyDef_36 p K r m) G

def wittWittDef {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef - WittVector.map C (θ w) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472)

end

def wittSubspaceDef_260 (q r : ℕ) (τ : CoreArithmeticNs2806 r → ℝ) : ℝ :=
  max (τ CoreArithmeticNs2806.coreArithmeticDef_472) (max (τ CoreArithmeticNs2806.mvpolyPolyDerivDef) ((r * τ CoreArithmeticNs2806.beta + τ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem) / q))

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (wittSubmoduleWittDef)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (primeDef_86 mvpolyPolyDef_18 primeDef_202)

def WittSubspaceNs170 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) (y : CoreArithmeticNs2806 r)
    (L U : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (N : ℕ), P ∈ wittSubmoduleWittDef p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * deg_ne_lem p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) ∉ (U.coeff j).vars) →
    ∃ R : CoreArithmeticNs16 K (matrixLinearDef_134 r m),
      ev K (primeDef_54 2 (m + 1)) ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U]
          (D p K I P) =
        mvpolyPolyDef_868 p K r m y ^ N * R

def PolynomialRingsNs1606 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : CoreArithmeticNs2806 r) (N : ℕ)
      (Q R : CoreArithmeticNs16 K (matrixLinearDef_134 r m))
    (ω : CoreArithmeticNs2806 r → ℝ) (γ : ℝ), Q = mvpolyPolyDef_868 p K r m y ^ N * R → Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω γ →
    R ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω (γ - N * ω y)

def WittSubspaceNs798 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → CoreArithmeticNs2806 r) (N : Fin n → ℕ)
    (Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)), Function.Injective y → (∀ j, ∃ R, Q = mvpolyPolyDef_868 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, mvpolyPolyDef_868 p K r m (y j) ^ N j) * R

def WittSubspaceNs572 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))
    (x : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (D' Λ Γ : ℝ),
    P ∈ IsSubmoduleAbsLePred p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w]) P -
        primeDef_86 p K m P x ![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] ∈
      submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((Λ + Γ) * D')

def WittSubspaceNs976 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))),
    WittVector.truncate (m + 1) (wittWittDef p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) +
          wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def WittSubspaceNs154 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittWittDef p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472).coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) + Y * w).coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1
                (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (wittMvpolyPolyDef_36 p K r m) P -
        ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          primeDef_86 p K m P
            ![WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) + Y * w]
            ![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] ∈
      submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def WittSubspaceNs164 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (y : CoreArithmeticNs2806 r) (L U : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (E' : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (N : ℕ), P ∈ wittSubmoduleWittDef p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) ∉ (U.coeff j).vars) →
    ∃ R, primeDef_86 p K m P ![L, WittVector.map C θ * L + threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y ^ e * U] E' =
        mvpolyPolyDef_868 p K r m y ^ N * R

def ArtinGaloisNs2116 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (mvpolyPolyDef_18 p K m) (ρ j)) ∈ submoduleDef_232 p K r m k ρ

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (IsWittSubmoduleWittLePred2 IsSubmoduleAbsWittExistsPred wittSubspaceDef_772 wittSubspaceDef_568 wittSubspaceDef_852 wittSubspaceDef_242 IsCoeffNatDegTotDegLePred IsCardLePred44)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (PolynomialRingsNs1116 WittSubspaceNs864 MatrixLinearNs1148 WittSubspaceNs294 primeDef_202 wittMvpolyPolyDef_10)
open Arithmetic2.WittSubspaceNs82 (MvpolyPolyInjStruct)
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def mvpolyPolyProdDef_18 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (CoreArithmeticNs2806 r) K :=
  ∏ j, X (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ (ex r j - 1)

def WittSubspaceMiscNs : Prop := PolynomialRingsNs1116 → WittSubspaceNs864 → WittSubspaceNs154 → WittSubspaceNs164 → MatrixLinearNs1148 →
    PolynomialRingsNs1606 →
  MvpolyPolyInjStruct →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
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

def WittSubspaceFreeNs : Prop := PolynomialRingsNs1116 → WittSubspaceNs864 → WittSubspaceNs154 → WittSubspaceNs164 → WittSubspaceNs798 →
    MvpolyPolyInjStruct →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (N₀ : ℕ),
    P ∈ IsWittSubmoduleWittLePred2 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀ →
    ev K _ (wittMvpolyPolyDef_36 p K r m) P ∈
      (Submodule.span K {IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ wittSubspaceDef_852 s l m} ⊔
          submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M)) *
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (wittMvpolyPolyDef_10 q r s l m κ : ℝ)

def WittSubspaceRelationsNs : Prop := WittSubspaceNs294 → WittSubspaceMiscNs → WittSubspaceFreeNs → ArtinGaloisNs2116 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    IsPolynomialRingsExistsPred102 p _ K h ∈ IsSubmoduleAbsWittExistsPred p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (ArtinGaloisNs1088 A : Fin n → CoreArithmeticNs16 K (matrixLinearDef_134 r m)),
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
            IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) -
          ∑ j, mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 j * A j ∈
        submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) *
          IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (2 * wittMvpolyPolyDef_10 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 κ ∧
          ArtinGaloisNs1088 j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (2 * wittMvpolyPolyDef_10 q r s l m κ : ℝ) ∧
        (∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
          ArtinGaloisNs1088 j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ
            ((wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ
                CoreArithmeticNs2806.beta)) ∧
        ArtinGaloisNs1088 j ∈ (Submodule.span K {mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead ^ wittSubspaceDef_852 s l m} ⊔
            submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M)) *
          IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (4 * wittMvpolyPolyDef_10 q r s l m κ : ℝ)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (IsSubmoduleAbsWittExistsPred wittSubspaceDef_772 wittSubspaceDef_242 IsCardLePred44 absDef_528)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (WittSubspaceNs294)

def submodulePrimeDef_10 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : WittSubspaceNs46 p) (θ : Fin n → WittSubspaceNs46 p)
    (s₀ n₀ M : WittSubspaceNs46 p)
    (τ : CoreArithmeticNs2806 r → ℝ) : ℕ → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)) :=
  submoduleMvpolyPolyDef_8 p (m + 1) k (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) (mvpolyPolyProdDef_22 g₀ θ) s₀ n₀ M) (mvpolyPolyAbsDef_64 r)
      (mvpolyPolyAbsDef_62 q s l m κ) τ
    (absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r))

def PolynomialRingsNs470 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (CoreArithmeticNs2806 r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X CoreArithmeticNs2806.coreArithmeticDef_472 ^ δ = aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h * Q₁ + X
          CoreArithmeticNs2806.coreArithmeticDef_472 ^ G * Q₂ +
        (X CoreArithmeticNs2806.wittSubspaceDef_140 * X CoreArithmeticNs2806.coreArithmeticDef_472 + X CoreArithmeticNs2806.wittSubspaceDef_288 * X CoreArithmeticNs2806.mvpolyPolyDerivDef - C c) * Q₃

def IsMvpolyPolyPrimeLePred58 : Prop := WittSubspaceNs294 → WittSubspaceMiscNs → WittSubspaceFreeNs → ArtinGaloisNs2116 → WittSubspaceRelationsNs →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittSubspaceNs46 p) (θ : Fin q → WittSubspaceNs46 p) (s₀ n₀ M : WittSubspaceNs46 p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) h ∈ IsSubmoduleAbsWittExistsPred p (MatrixLinearNs370.AlgClosureLoc6 p) m θ (r ^ 2) l
            (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m * aeval
            ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) ∈
      (submodulePrimeDef_10 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submoduleDef_232 p (MatrixLinearNs370.AlgClosureLoc6 p) r m k
            (wittMvpolyPolyDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M)) *
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((IsCardLePred44 1 q r s l m κ / 2 : ℕ) : ℝ)

def MatrixLinearNs1726 : Prop := ArtinGaloisNs2116 → PolynomialRingsNs470 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → IsCardLePred44 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : WittSubspaceNs46 p) (θ : Fin q → WittSubspaceNs46 p) (s₀ n₀ M : WittSubspaceNs46 p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ (wittSubspaceDef_772 q s l m + δ)) ∈
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X CoreArithmeticNs2806.coreArithmeticDef_472) ^ mvpolyPolyAbsDef_62 q s l m κ 1} ⊔
        submoduleDef_232 p (MatrixLinearNs370.AlgClosureLoc6 p) r m k
            (wittMvpolyPolyDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
          {IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p)
              (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m * aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h)}) *
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((IsCardLePred44 1 q r s l m κ / 2 : ℕ) : ℝ)

def PolynomialRingsNs1050 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ (wittSubspaceDef_772 q s l m + δ)) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1
              (IsCardLePred44 1 q r s l m κ : ℝ) ∧
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ (wittSubspaceDef_772 q s l m + δ)) ∈
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ (absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r) 1)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (wittSubspaceDef_772 wittSubspaceDef_242 IsCardLePred44 absDef_218 absDef_384 wittSubspaceDef_902 absDef_528)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (WittSubspaceNs294)

theorem witt_subspace_prop_lem_356 (h_step_hyp_42678 : WittSubspaceNs294) (h_step_hyp_45034 : WittSubspaceMiscNs) (h_eq_hyp_5814 : WittSubspaceFreeNs) (h_step_hyp_25156 : ArtinGaloisNs2116)
    (h_step_hyp_19804 : WittSubspaceRelationsNs) (h_step_hyp_47012 : IsMvpolyPolyPrimeLePred58) (h_step_hyp_56286 : PolynomialRingsNs470) (h_step_hyp_55878 : MatrixLinearNs1726)
    (h_step_hyp_31798 : PolynomialRingsNs1050) : IsPrimeInjCoeffExistsPred := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1) := by
    unfold absDef_218 absDef_384; positivity
  have hSB : IsCardLePred44 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ
          (1 + 1)) := rfl
  have norm_le_lem_480 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ absDef_218 1 q s l m κ (1 + 1) := by
      unfold absDef_218 absDef_384
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hhom, hδ, hmem⟩ := hC p (MatrixLinearNs370.AlgClosureLoc6 p) θ (r ^ 2) hθ norm_le_lem_480 hκ
  refine ⟨wittSubspaceDef_772 q s l m + δ, ?_⟩
  have h_le_hyp_916 : 2 * (IsCardLePred44 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := h_step_hyp_47012 h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 h_step_hyp_19804 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := h_step_hyp_55878 h_step_hyp_25156 h_step_hyp_56286 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ infPlaceFinPlaceDiscrDef hhom hδ
  obtain ⟨h2, h3⟩ := h_step_hyp_31798 q s l m κ r hq hr p (MatrixLinearNs370.AlgClosureLoc6 p) δ hδ τ hτ
  have key := Arithmetic2.A.matrix_linear_prop_of_submodule_lem_28 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : CoreArithmeticNs2806 r => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p))
      (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) (mvpolyPolyProdDef_22 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r))
    (U := fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (mvpolyPolyAbsDef_64 r j)) ^ mvpolyPolyAbsDef_62 q s l m κ j)
    (F := fun j => if j = 0 then
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p)
              (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m * aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h)
      else IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ (wittSubspaceDef_772 q s l m + δ)))
    (d := 1) le_rfl h_le_hyp_916 ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨Arithmetic2.A.matrix_linear_le_lem_738 (by exact_mod_cast hk) h2, h3⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056

end
