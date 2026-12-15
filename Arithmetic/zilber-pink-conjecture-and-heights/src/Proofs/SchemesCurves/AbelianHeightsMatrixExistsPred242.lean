module
public import Proofs.PolynomialRings.AbelianHeightsMatrixMatrix60

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial

def IsMatrixExistsPred242 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → IsMatrixMatrixExistsPred16 M τ τ' →
    ∃ γ, IsMvpolyPolyMatrixMemPred M γ ∧ τ' = matrixMatrixDef_20 γ τ

def IsMatrixEqPred54 (g M : ℕ) : Prop :=
  ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    IsMvpolyPolyMatrixMemPred M γ → Siegel τ → matrixMatrixDef_20 γ τ = τ → γ = 1 ∨ γ = -1

def IsSchemesCurvesExistsPred10 (g M : ℕ) [NeZero M] : Prop :=
  (∃ s, IsPolynomialRingsPropPred56 s ∧ mvpolyPolyDef_1362 (g := g) M s ∉ mvpolyPolyIdealDef_90 g M) ∧
    ∀ s, IsPolynomialRingsPropPred56 s →
      Algebra.Smooth ℂ
        (Localization.Away (Ideal.Quotient.mk (mvpolyPolyIdealDef_90 g M) (mvpolyPolyDef_1362 M s)))

def IsSchemesCurvesExistsPred66 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    IsMatrixExistsPred242 g M ∧ IsMatrixEqPred54 g M ∧
      (haveI : NeZero M := ⟨hM.ne'⟩; IsSchemesCurvesExistsPred10 g M)

def IsMatrixDetNeZeroPred2 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → Siegel τ →
      (matrixMatrixDef_60 γ τ).det ≠ 0 ∧ Siegel (matrixMatrixDef_20 γ τ)

def IsMatrixMemPred : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → Siegel τ →
      matrixMatrixDef_20 (γ * δ) τ = matrixMatrixDef_20 γ (matrixMatrixDef_20 δ τ) ∧
        matrixMatrixDef_20 (-γ) τ = matrixMatrixDef_20 γ τ

def IsMatrixExistsPred96 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → Siegel τ → matrixMatrixDef_20 γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def MatrixStruct12 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → CoreArithmeticNs3394 n γ → γ = 1

def IsMatrixEqPred12 (g M : ℕ) : Prop :=
  ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, IsMvpolyPolyMatrixMemPred M γ →
    CoreArithmeticNs3394 3 γ ∨ CoreArithmeticNs3394 3 (-γ)

def IsDiffOnDiffMatrixEqPred : Prop :=
  ∀ (g M : ℕ) (c : CoreArithmeticNs3768 g M) (τ Δ : Matrix (Fin g) (Fin g) ℂ), Δ.IsSymm →
    DifferentiableOn ℂ (fun t : ℂ => matrixDef_668 M (τ + t • Δ) c) {t | Siegel (τ + t • Δ)}

def IsPrimeEqPred76 : Prop :=
  ∀ g M : ℕ, (mvpolyPolyIdealDef_90 g M).IsPrime

def IsSchemesCurvesEqPred54 : Prop :=
  IsDiffOnDiffMatrixEqPred → IsPrimeEqPred76

def InjStruct44 : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (w : B) (u : A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) → IsUnit u →
      algebraMap A B u = w ^ k → Algebra.adjoin A {w} = ⊤ → Algebra.Etale A B

def IdealInjStruct : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (ι : Type) [Finite ι] (w : ι → B) (u : ι → A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) →
      (∀ i, algebraMap A B (u i) = w i ^ k) → Ideal.span (Set.range u) = ⊤ →
      (∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i) →
      Algebra.adjoin A (Set.range w) = ⊤ → Algebra.Etale A B

def IsSchemesCurvesEqPred124 : Prop :=
  InjStruct44 → IdealInjStruct

end Arithmetic2.AbelianHeights

