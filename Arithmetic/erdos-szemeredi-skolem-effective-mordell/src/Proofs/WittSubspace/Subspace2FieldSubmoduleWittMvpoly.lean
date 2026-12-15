module
public import Proofs.CoreArithmetic.Subspace2CoreArithmetic886
public import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFrames

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2

def submoduleWittMvpolyDef (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (m k : ℕ) (ρ : MatrixLinearStruct120 N q d → MvPolynomial (MatrixLinearNs966 N q d) R)
    (τ : MatrixLinearNs966 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => m) :=
  null (ι := MatrixLinearNs966 N q d × Fin d) (κ := MatrixLinearStruct120 N q d × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => m) (MatrixLinearNs370.AlgClosureLoc6 p) (l, x.2)) (ρ x.1)) (fun x => τ x.1) γ
    (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (absDef_234 j, i))) ^ g j)

def IsWittMatrixDetNeZeroPred6 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], polynomialRingsDef_150 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    combinatoricsGraphDef_306 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p)
            (∏ i, X (MatrixLinearNs966.IsSuppAbsLePred, i) ^ coreArithmeticDef_228 N q d t * X (MatrixLinearNs966.g, i) ^ coreArithmeticDef_226 N q d t * X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i) ^ ex i) ∈
      submoduleWittMvpolyDef p N q d σ (coreArithmeticDef_2596 N q t + 1) (polynomialRingsDef_150 N q d t u)
        (mvpolyPolyAbsDef_6 R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_776 N q d t) (matrixLinearDef_1192 N q t) (polynomialRingsDef_772 N q t)) (absSumDef_6 N q d t c h') (absDef_352 N q d t u h')
        (absDef_432 N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def MatrixLinearNs1086 {N q d : ℕ} (z : MatrixLinearNs966 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z MatrixLinearNs966.IsSuppAbsLePred) * Algebra.norm ℤ (z MatrixLinearNs966.g) * Algebra.norm ℤ (z MatrixLinearNs966.mvpoly_poly_eq_lem_10) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure MatrixStruct108 (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ)
    (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : MatrixLinearNs966 N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (mvpolyPolyAbsDef_6 (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_776 N q d t) (matrixLinearDef_1192 N q t) (polynomialRingsDef_772 N q t) x) = 0
  coeff : ∀ x a, WittSubspaceNs70.logHeightFinrankDef_2 ((mvpolyPolyAbsDef_6 (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_776 N q d t) (matrixLinearDef_1192 N q t) (polynomialRingsDef_772 N q t) x).coeff a) ≤ o
  size : ∀ l, WittSubspaceNs70.logHeightFinrankDef_2 (z l) ≤ absSumDef_6 N q d t c h' l * J
  weight : ∀ l, absSumDef_6 N q d t c h' l ≤ polynomialRingsDef_150 N q d t u
  IsCoreArithmeticLtPred24 : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  core_arithmetic_le_lem_5736 : combinatoricsGraphDef_306 ≤ d
  mvpoly_poly_matrix_exists_lem_12 : j₁ ≠ j₂
  norm_lt_of_prime_lem : ∀ j ≤ d, artinGaloisDef (Algebra.norm ℤ (z (absDef_234 j))) ≤ (polynomialRingsDef_150 N q d t u : ℝ) * J ∧ 0 ≤ absDef_352 N q d t u h' j ∧
    absDef_352 N q d t u h' j + 1 / (polynomialRingsDef_150 N q d t u : ℝ) ≤ absDef_432 N q d t u j * (artinGaloisDef (Algebra.norm ℤ (z (absDef_234 j))) / J)
  ne : MatrixLinearNs1086 z B M M₀ ≠ 0
  small : artinGaloisDef (MatrixLinearNs1086 z B M M₀) ≤ (polynomialRingsDef_150 N q d t u : ℝ) * J
end Field

def IsInfPlaceFinPlaceFinrankNeZeroPred8 (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (h_eq_hyp_2504 : InfinitePlace F → Fin q) (IsArtinGaloisExistsPred252 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) →
    (∀ w i b, w (finPlaceMatrixSumDef B (h_eq_hyp_2504 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (finPlaceMatrixSumDef B (IsArtinGaloisExistsPred252 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J -
        ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * discrLogAbsDef_4 T B ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) → J / ((u : ℝ) + 1) < affineHeight ξ →
    ∃ (z : MatrixLinearNs966 N q d → 𝓞 F) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), MatrixStruct108 N q d t u B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ c' h' ((cF N q d t u : ℝ) * discrLogAbsDef_4 T B) J z

def IsMatrixCardLePred4 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (MatrixLinearNs966 N q d) ≤ polynomialRingsDef_150 N q d t u ∧ Fintype.card (MatrixLinearStruct120 N q d) ≤ polynomialRingsDef_150 N q d t u ∧
    d + 1 ≤ polynomialRingsDef_150 N q d t u ∧ coreArithmeticDef_2596 N q t + 1 ≤ polynomialRingsDef_150 N q d t u ∧ (∀ j ≤ d, absDef_432 N q d t u j ≤ polynomialRingsDef_150 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ)
      (j₁ j₂ : Fin N) (x : MatrixLinearStruct120 N q d),
      (mvpolyPolyAbsDef_6 R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_776 N q d t) (matrixLinearDef_1192 N q t) (polynomialRingsDef_772 N q t) x).totalDegree ≤ polynomialRingsDef_150 N q d t u

def FinPlaceDiscrMatrixStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q N : ℕ) (T : Finset (FinitePlace F))
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)),
    0 ≤ Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ discrLogAbsDef_4 T B

end Arithmetic2.Roth.Subspace2
