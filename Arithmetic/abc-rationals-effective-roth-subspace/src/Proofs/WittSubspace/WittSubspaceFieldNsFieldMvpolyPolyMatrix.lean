import Proofs.CoreArithmetic.WittSubspaceFieldNsCoreArithmetic2898
import Proofs.WittSubspace.WittSubspaceFieldNsInfPlaceFin
import Proofs.WittSubspace.WittSubspaceNs696FieldMvpolyPolyMatrix

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial _root_.NumberField Arithmetic2

def mvpolyPolyMatrixDef_64 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) : MatrixLinearStruct120 N q d → MvPolynomial (MatrixLinearNs966 N q d) R :=
  mvpolyPolyAbsDef_72 R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_430 N q d t) (coreArithmeticDef_2922 N q t) (coreArithmeticDef_1526 N q t) (prod_eq_lem_196 N q t)

def submoduleWittMvpolyDef_4 (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (m k : ℕ)
    (ρ : MatrixLinearStruct120 N q d → MvPolynomial (MatrixLinearNs966 N q d) R) (τ : MatrixLinearNs966 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => m) :=
  null (ι := MatrixLinearNs966 N q d × Fin d) (κ := MatrixLinearStruct120 N q d × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => m) (MatrixLinearNs370.AlgClosureLoc6 p) (l, x.2)) (ρ x.1))
          (fun x => τ x.1) γ
    (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (absDef_234 j, i))) ^ g j)

def IsWittMatrixDetNeZeroPred2 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], polynomialRingsDef_92 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    combinatoricsGraphDef_306 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p)
            (∏ i, X (MatrixLinearNs966.IsSuppAbsLePred, i) ^ coreArithmeticDef_2268 N q d t * X (MatrixLinearNs966.g, i) ^ coreArithmeticDef_2502 N q d t * X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i) ^ ex i) ∈
      submoduleWittMvpolyDef_4 p N q d σ (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
        (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂) (absSumDef_10 N q d t c h') (IsAbsLePred74 N q d t u h')
            (absDef_64 N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def CoreArithmeticNs3762 {N q d : ℕ} (z : MatrixLinearNs966 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z MatrixLinearNs966.IsSuppAbsLePred) * Algebra.norm ℤ (z MatrixLinearNs966.g) * Algebra.norm ℤ (z MatrixLinearNs966.mvpoly_poly_eq_lem_10) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure MatrixStruct96 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (val_fld_3768 : Fin d → Fin q)
    (M M₀ : ℤ)
    (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : MatrixLinearNs966 N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (mvpolyPolyMatrixDef_64 N q d t (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x) = 0
  coeff : ∀ x a, WittSubspaceNs70.logHeightFinrankDef_2 ((mvpolyPolyMatrixDef_64 N q d t (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, WittSubspaceNs70.logHeightFinrankDef_2 (z l) ≤ absSumDef_10 N q d t c h' l * J
  weight : ∀ l, absSumDef_10 N q d t c h' l ≤ polynomialRingsDef_92 N q d t u
  IsCoreArithmeticLtPred24 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  core_arithmetic_le_lem_5736 : combinatoricsGraphDef_306 ≤ d
  mvpoly_poly_matrix_exists_lem_12 : j₁ ≠ j₂
  norm_lt_of_prime_lem : ∀ j ≤ d, Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (absDef_234 j))) ≤ (polynomialRingsDef_92 N q d t u : ℝ) * J ∧ 0 ≤
          IsAbsLePred74 N q d t u h' j ∧
    IsAbsLePred74 N q d t u h' j + 1 / (polynomialRingsDef_92 N q d t u : ℝ) ≤
        absDef_64 N q d t u j * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (absDef_234 j))) / J)
  ne : CoreArithmeticNs3762 z B M M₀ ≠ 0
  small : Arithmetic2.artinGaloisDef (CoreArithmeticNs3762 z B M M₀) ≤ (polynomialRingsDef_92 N q d t u : ℝ) * J
end Field

def IsInfPlaceFinPlaceFinrankNeZeroPred12 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_eq_hyp_2504 : InfinitePlace F → Fin q) (IsArtinGaloisExistsPred252 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, finPlaceMatrixSumDef B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    idealNormIdealLogDef T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (finPlaceMatrixSumDef B (h_eq_hyp_2504 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (finPlaceMatrixSumDef B (IsArtinGaloisExistsPred252 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finPlaceIdealNormIdealDef_10 T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * finPlaceDiscrLogDef_2 B ≤ J →
    (coreArithmeticDef_1408 N q t : ℝ) * Real.log (finPlaceIdealNormIdealDef_4 T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
        J / ((u : ℝ) + 1) < affineHeight ξ →
    ∃ (z : MatrixLinearNs966 N q d → 𝓞 F) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixStruct96 N q d t u B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ c' h'
          ((cF N q d t u : ℝ) * finPlaceDiscrLogDef_2 B) J z

def IsMatrixCardLePred : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (MatrixLinearNs966 N q d) ≤ polynomialRingsDef_92 N q d t u ∧ Fintype.card (MatrixLinearStruct120 N q d) ≤ polynomialRingsDef_92 N q d t u ∧
    d + 1 ≤ polynomialRingsDef_92 N q d t u ∧ coreArithmeticDef_1244 N q t + 1 ≤ polynomialRingsDef_92 N q d t u ∧ (∀ j ≤ d, absDef_64 N q d t u j ≤ polynomialRingsDef_92 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ)
        (combinatoricsGraphDef_306 : ℕ)
      (j₁ j₂ : Fin N) (x : MatrixLinearStruct120 N q d),
      (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x).totalDegree ≤ polynomialRingsDef_92 N q d t u

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
