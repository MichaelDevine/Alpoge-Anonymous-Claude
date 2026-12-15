import Proofs.WittSubspace.WittSubspaceFieldNsFieldMvpolyPolyMatrix
import Proofs.WittSubspace.WittSubspaceNs696WittWittTeichmullerCoeff
import Proofs.MatrixLinear.WittSubspaceNs696SubmodulePrime14
import Proofs.WittSubspace.WittSubspaceFieldNsWittSubspaceLe

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def wittMatrixDef_28 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    ArtinGaloisNs1088 p (MatrixLinearStruct120 N q d × Fin d) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => m) (MatrixLinearNs370.AlgClosureLoc6 p) (l, x.2))
    (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x.1)

def wittDef_112 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
      MatrixLinearNs966 N q d × Fin d => m)
    (a b) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => m) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y b j, i)

def wittDef_66 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => m) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
        MatrixLinearNs966 N q d × Fin d => m :=
  IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t *
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => m) (wittDef_112 p N q d m i a) P

def wittMatrixWittDef_2 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :=
  ((B f).map (σ i))⁻¹
end

def primeDef_78 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1 :=
  IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i : Fin d, X (MatrixLinearNs966.IsSuppAbsLePred, i) ^ coreArithmeticDef_2268 N q d t * X (MatrixLinearNs966.g, i) ^ coreArithmeticDef_2502 N q d t)

def mvpolyPolyDef_1124 (p : ℕ) [Fact p.Prime] (N q d t : ℕ)
    (h : Fin d → MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1 :=
  IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i : Fin d, aeval ![X (MatrixLinearNs966.a, i), X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i)] (h i))

def artinGaloisDef_1394 (N q d t : ℕ) : ℕ :=
  (coreArithmeticDef_2268 N q d t * (coreArithmeticDef_430 N q d t + 1) + coreArithmeticDef_1994 N q d t + coreArithmeticDef_1526 N q t + coreArithmeticDef_166 N q t + 4) ^ 4

def artinGaloisDef_836 (N q d t u : ℕ) : ℕ := polynomialRingsDef_92 N q d t u / 2

def IsWittMatrixDetNeZeroPred14 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], polynomialRingsDef_92 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
      (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
    (γ : ℝ), P ∈ submoduleAbsDef_16 p _ _ 1 γ → γ ≤ coreArithmeticDef_1994 N q d t →
    (∀ f j, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N
        (wittMatrixWittDef_2 p N q d σ B i f)) P ∈
      IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 {j}) (kappa9 N q t * coreArithmeticDef_2268 N q d t)) →
    ∃ R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1,
      R' ∈ IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t) ∧ R' ∈ IsSubmoduleAbsLePred p _ _ (fun x => absSumDef_10 N q d t c h' x.1)
          (IsAbsLePred74 N q d t u h' 0 / d) ∧
      wittDef_66 p N q d t (coreArithmeticDef_1244 N q t + 1) i a P - R' ∈
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t)

def IsWittMatrixDetNeZeroPred20 : Prop :=
  LinIndepMatrixDetStruct2 → IsWittMatrixDetNeZeroPred10 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime],
      polynomialRingsDef_92 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
      (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
    (γ : ℝ), P ∈ submoduleAbsDef_16 p _ _ 1 γ → γ ≤ coreArithmeticDef_1994 N q d t →
    (∀ f j, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t) N
        (wittMatrixWittDef_2 p N q d σ B i f)) P ∈
      IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 {j}) (kappa9 N q t * coreArithmeticDef_2268 N q d t + 1)) →
    wittDef_66 p N q d t (coreArithmeticDef_1244 N q t + 1) i a P ∈
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.val_exists_lem, i)) ^ coreArithmeticDef_2268 N q d t} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1394 N q d t)

def IsWittMatrixDetNeZeroPred8 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], polynomialRingsDef_92 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    combinatoricsGraphDef_306 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ coreArithmeticDef_2502 N q d t) ∧
    primeDef_78 p N q d t * mvpolyPolyDef_1124 p N q d t h ∈
      (submoduleWittMvpolyDef_4 p N q d σ (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u) (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂)
          (absSumDef_10 N q d t c h') (IsAbsLePred74 N q d t u h') (absDef_64 N q d t u) 1 ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))) *
        IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_836 N q d t u)

def IsWittMatrixPrimeLePred2 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
      (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (x : MatrixLinearStruct120 N q d) (i : Fin d), 1 ≤ polynomialRingsDef_92 N q d t u →
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (map ((iterateFrobenius (MatrixLinearNs370.AlgClosureLoc6 p) p (coreArithmeticDef_1244 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x))) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
        (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1))

def IsArtinGaloisEqPred2090 : Prop :=
  IsWittMatrixPrimeExistsPred4 → LinIndepMatrixDetStruct2 → IsWittMatrixDetNeZeroPred10 → IsPrimeInjNeZeroPred → IsWittMatrixPrimeLePred2 → IsWittMatrixDetNeZeroPred14 →
      IsWittMatrixDetNeZeroPred20 → IsWittMatrixDetNeZeroPred8

def IsArtinGaloisLePred176 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_2502 N q d t) : ℕ) +
        4 * (absDef_60 N q d t u (d + 1) + absDef_54 N q d t u (d + 1) + coreArithmeticDef_2502 N q d t + 2) ≤ artinGaloisDef_836 N q d t u ∧
      2 * artinGaloisDef_836 N q d t u ≤ polynomialRingsDef_92 N q d t u

def IsArtinGaloisEqPred722 : Prop := IsWittMatrixDetNeZeroPred8 → IsMvpolyPolyPrimeEqPred6 → IsArtinGaloisLePred176 → IsWittMatrixPrimeLePred2 → IsWittMatrixDetNeZeroPred2

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
