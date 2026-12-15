import Proofs.CoreArithmetic.WittSubspaceNs696Kappa4
import Proofs.WittSubspace.Subspace2FinPlaceDiscrPart2
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial _root_.NumberField Arithmetic2

def mvpolyPolyMatrixDef_46 (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d
    → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) : MvpolyPolyMatrixStruct60 N q d (kappa5 N t) → MvPolynomial (MatrixLinearNs1618 N q d (kappa5
        N t)) R :=
  mvpolyPolyAbsDef_54 R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa13 N q d t) (sumDef_402 N q t) (kappa15 N q t)

def submoduleWittMvpolyDef_12 (p : ℕ) [Fact p.Prime] (N q d r₁ : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (m k : ℕ)
    (ρ : MvpolyPolyMatrixStruct60 N q d r₁ → MvPolynomial (MatrixLinearNs1618 N q d r₁) R) (τ : MatrixLinearNs1618 N q d r₁ → ℝ) (γ : ℕ → ℝ) (g :
        ℕ → ℕ) :
    ℕ → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d r₁ × Fin d => m) :=
  null (ι := MatrixLinearNs1618 N q d r₁ × Fin d) (κ := MvpolyPolyMatrixStruct60 N q d r₁ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d r₁ × Fin d => m) (MatrixLinearNs370.AlgClosureLoc6 p) (l, x.2)) (ρ
          x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (absDef_166 j, i))) ^ g j)

def IsWittMatrixDetNeZeroPred24 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    combinatoricsGraphDef_306 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p)
            (∏ i, X (MatrixLinearNs1618.IsSuppAbsLePred, i) ^ kappa12 N q d t * X (MatrixLinearNs1618.g, i) ^ kappa16 N q d t * X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i) ^ ex
                i) ∈
      submoduleWittMvpolyDef_12 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u)
        (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂) (absSumDef_2 N q d t c h') (absDef_210 N q d t u h') (absDef_462 N q d
            t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def matrixDetProdDef {N q d r₁ : ℕ} (z : MatrixLinearNs1618 N q d r₁ → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀
    : ℤ) : ℤ :=
  Algebra.norm ℤ (z MatrixLinearNs1618.IsSuppAbsLePred) * Algebra.norm ℤ (z MatrixLinearNs1618.g) * Algebra.norm ℤ (z MatrixLinearNs1618.mvpoly_poly_eq_lem_10) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure MatrixStruct122 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (val_fld_3768 : Fin d → Fin q) (M
    M₀ : ℤ)
    (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : MatrixLinearNs1618 N q d (kappa5 N t) → 𝓞
             F) : Prop where
  rel : ∀ x, eval z (mvpolyPolyMatrixDef_46 N q d t (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x) = 0
  coeff : ∀ x a, WittSubspaceNs70.logHeightFinrankDef_2 ((mvpolyPolyMatrixDef_46 N q d t (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, WittSubspaceNs70.logHeightFinrankDef_2 (z l) ≤ absSumDef_2 N q d t c h' l * J
  weight : ∀ l, absSumDef_2 N q d t c h' l ≤ kappa22 N q d t u
  IsCoreArithmeticLtPred24 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  core_arithmetic_le_lem_5736 : combinatoricsGraphDef_306 ≤ d
  mvpoly_poly_matrix_exists_lem_12 : j₁ ≠ j₂
  norm_lt_of_prime_lem : ∀ j ≤ d, Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (absDef_166 j))) ≤ (kappa22 N q d t u :
          ℝ) * J ∧ 0 ≤ absDef_210 N q d t u h' j ∧
    absDef_210 N q d t u h' j + 1 / (kappa22 N q d t u : ℝ) ≤ absDef_462 N q d t u j * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ
        (z (absDef_166 j))) / J)
  ne : matrixDetProdDef z B M M₀ ≠ 0
  small : Arithmetic2.artinGaloisDef (matrixDetProdDef z B M M₀) ≤ (kappa22 N q d t u : ℝ) * J
end Field

def IsInfPlaceFinPlaceFinrankNeZeroPred4 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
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
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) +
        1) < affineHeight ξ →
    ∃ (z : MatrixLinearNs1618 N q d (kappa5 N t) → 𝓞 F) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixStruct122 N q d t u B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ c' h' ((cF N q d t u :
          ℝ) * finPlaceDiscrLogDef_2 B) J z

def IsMatrixCardLePred2 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (MatrixLinearNs1618 N q d (kappa5 N t)) ≤ kappa22 N q d t u ∧ Fintype.card (MvpolyPolyMatrixStruct60 N q d (kappa5 N
        t)) ≤ kappa22 N q d t u ∧
    d + 1 ≤ kappa22 N q d t u ∧ kappa10 N q t + 1 ≤ kappa22 N q d t u ∧ (∀ j ≤ d, absDef_462 N q d t u j ≤ kappa22 N q d
        t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ :
        ℤ) (combinatoricsGraphDef_306 : ℕ)
      (j₁ j₂ : Fin N) (x : MvpolyPolyMatrixStruct60 N q d (kappa5 N t)),
      (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x).totalDegree ≤ kappa22 N q d t u

def DiscrMatrixLogStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ finPlaceDiscrLogDef_2 B

end ExplicitBounds.WittSubspaceNs696
