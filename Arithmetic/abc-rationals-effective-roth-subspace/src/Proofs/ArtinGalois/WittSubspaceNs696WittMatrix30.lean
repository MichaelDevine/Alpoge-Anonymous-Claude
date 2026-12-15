import Proofs.WittSubspace.WittSubspaceNs696FieldMvpolyPolyMatrix
import Proofs.WittSubspace.WittSubspaceNs696WittWittTeichmullerCoeff
import Proofs.MatrixLinear.WittSubspaceNs696SubmodulePrime14
import Proofs.WittSubspace.WittSubspaceNs696WittMatrix12
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def wittMatrixDef_30 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    ArtinGaloisNs1088 p (MvpolyPolyMatrixStruct60 N q d (kappa5 N t) × Fin d) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin
        d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => m) (MatrixLinearNs370.AlgClosureLoc6 p) (l, x.2))
    (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x.1)

def wittDef_84 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5
      N t) × Fin d => m)
    (a b) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => m) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y b j, i)

def wittDef_80 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => m) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N
        t) × Fin d => m :=
  IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.IsSuppAbsLePred, i)) ^ kappa12 N q d t *
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => m) (wittDef_84 p N q d t m i a) P

def wittMatrixWittDef_6 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) :=
  ((B f).map (σ i))⁻¹
end

def primeDef_40 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i : Fin d, X (MatrixLinearNs1618.IsSuppAbsLePred, i) ^ kappa12 N q d t * X (MatrixLinearNs1618.g, i) ^ kappa16 N q
          d t)

def mvpolyPolyDef_426 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2)
    (MatrixLinearNs370.AlgClosureLoc6 p)) :
    CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 :=
  IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i : Fin d, aeval ![X (MatrixLinearNs1618.a, i), X (MatrixLinearNs1618.mvpoly_poly_eq_lem_10, i)] (h i))

def artinGaloisDef_1582 (N q d t : ℕ) : ℕ :=
  (kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4) ^ 4

def artinGaloisDef_326 (N q d t u : ℕ) : ℕ := kappa22 N q d t u / 2

def IsWittMatrixDetNeZeroPred22 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
      Fin N => kappa10 N q t + 1)
    (γ : ℝ), P ∈ submoduleAbsDef_16 p _ _ 1 γ → γ ≤ kappa14 N q d t →
    (∀ f j, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i
        f)) P ∈
      IsSubmoduleAbsLePred4 p _ _ (wittSubspaceDef_564 {j}) (kappa9 N q t * kappa12 N q d t)) →
    ∃ R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1,
      R' ∈ IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1582 N q d t) ∧ R' ∈ IsSubmoduleAbsLePred p _ _ (fun x => absSumDef_2 N q d t c h' x.1) (absDef_210 N
          q d t u h' 0 / d) ∧
      wittDef_80 p N q d t (kappa10 N q t + 1) i a P - R' ∈
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1)) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1582 N q d t)

def IsWittMatrixDetNeZeroPred12 : Prop :=
  IsWittMatrixDetNeZeroPred18 → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact
      p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
      Fin N => kappa10 N q t + 1)
    (γ : ℝ), P ∈ submoduleAbsDef_16 p _ _ 1 γ → γ ≤ kappa14 N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (submoduleDef_178 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N e)
          (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i
              f)) P) ∈
        IsSubmoduleAbsLePred8 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) *
            kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1))) →
    wittDef_80 p N q d t (kappa10 N q t + 1) i a P ∈
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs1618.val_exists_lem, i)) ^ kappa12 N q d t} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))) * IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_1582 N q d t)

def IsWittMatrixDetNeZeroPred : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], kappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N),
    combinatoricsGraphDef_306 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (MatrixLinearNs370.AlgClosureLoc6 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ kappa16 N q d t) ∧
    primeDef_40 p N q d t * mvpolyPolyDef_426 p N q d t h ∈
      (submoduleWittMvpolyDef_12 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306
          j₁ j₂)
          (absSumDef_2 N q d t c h') (absDef_210 N q d t u h') (absDef_462 N q d t u) 1 ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))) *
        IsSubmoduleAbsLePred p _ _ 1 (artinGaloisDef_326 N q d t u)

def IsWittMatrixPrimeLePred4 : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector
      p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (x : MvpolyPolyMatrixStruct60 N q d (kappa5 N t)) (i : Fin d), 1 ≤ kappa22 N q d t u →
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (map ((iterateFrobenius (MatrixLinearNs370.AlgClosureLoc6 p) p (kappa10 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (mvpolyPolyMatrixDef_46 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x))) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1))

def IsArtinGaloisEqPred614 : Prop :=
  IsWittMatrixPrimeExistsPred8 → IsWittMatrixDetNeZeroPred18 → IsWittMatrixDetNeZeroPred10 → IsPrimeInjNeZeroPred → IsWittMatrixPrimeLePred4
      → IsWittMatrixDetNeZeroPred22 → IsWittMatrixDetNeZeroPred12 →
      IsWittMatrixDetNeZeroPred

def IsArtinGaloisLePred86 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (kappa12 N q d t + kappa16 N q d t) : ℕ) +
        4 * (kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) + kappa16 N q d t + 2) ≤ artinGaloisDef_326 N q d t u ∧
      2 * artinGaloisDef_326 N q d t u ≤ kappa22 N q d t u

def IsArtinGaloisEqPred1744 : Prop := IsWittMatrixDetNeZeroPred → IsMvpolyPolyPrimeEqPred6 → IsArtinGaloisLePred86 → IsWittMatrixPrimeLePred4 → IsWittMatrixDetNeZeroPred24

end ExplicitBounds.WittSubspaceNs696
