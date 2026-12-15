import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyStruct418
import Proofs.WittSubspace.WittSubspaceNs1056Prime202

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

def matrixLinearDef_780 (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) : ArtinGaloisNs1088 p (Fin 5) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (ρ j)

def submoduleDef_232 (k : ℕ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) : Submodule K (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  submoduleAbsDef_20 p K (m + 1) k (matrixLinearDef_780 p K r m ρ)

def mvpolyPolyDef_868 (y : CoreArithmeticNs2806 r) : CoreArithmeticNs16 K (matrixLinearDef_134 r m) := IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X y)

def wittMvpolyPolyDef_36 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
  ![threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef]

def wittMvpolyPolyDef_60 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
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
