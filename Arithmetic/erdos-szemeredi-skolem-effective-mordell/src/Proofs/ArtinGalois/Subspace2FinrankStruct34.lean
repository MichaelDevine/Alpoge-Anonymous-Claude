module
public import Proofs.WittSubspace.Subspace2NormExistsPred8

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def FinrankStruct34 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L : ℕ, 0 < L ∧
    L ≤ torsionBound (Module.finrank ℚ K) ∧ ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1

def IsFinrankInjExistsPred : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (β γ : Fin k → K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective β ∧ (∀ j, β j ≠ 0) ∧ IntermediateField.adjoin ℚ (Set.range β) = ⊤ ∧
      (∀ j, wittSubspaceDef_416 (β j) ≤ H) ∧ formHeight β ≤ k * H ∧
      (∀ j, wittSubspaceDef_416 (γ j) ≤ linearRecurrenceDef_94 k H) ∧ ∀ m, (u m : K) = ∑ j, γ j * β j ^ m

def InjStruct70 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k L hβ hγ : ℕ) (β γ : Fin k → K),
    Function.Injective β → (∀ j, β j ≠ 0) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) →
    (∀ j, wittSubspaceDef_416 (β j) ≤ hβ) → (∀ j, wittSubspaceDef_416 (γ j) ≤ hγ) → ∀ r : ℕ, r < L →
    ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ IsWittSubspaceNeZeroPred44 α ∧ (∀ s, e s ≠ 0) ∧
      (∀ s, wittSubspaceDef_416 (α s) ≤ L * hβ) ∧ (∀ s, wittSubspaceDef_416 (e s) ≤ k * (hγ + L * hβ + 1)) ∧
      ∀ m : ℕ, ∑ j, γ j * β j ^ (L * m + r) = ∑ s, e s * α s ^ m

def SumStruct92 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K),
    formHeight x ≤ ∑ j, wittSubspaceDef_416 (x j) ∧ affineHeight x ≤ formHeight x

def IsArtinGaloisExistsPred514 : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ) (R : ℝ), 0 < R → (∀ m, (normSumDef_4 e z R m).im = 0) →
    ∀ m₁, (normSumDef_4 e z R m₁).re < 0 → ∀ M : ℕ, ∃ m, M ≤ m ∧ (normSumDef_4 e z R m).re < 0

def IsArtinGaloisEqPred1116 : Prop := IsNormExistsPred8 → IsArtinGaloisExistsPred514

def DiscrLogNormStruct (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h D : ℕ) (α e : Fin n → K),
    IsWittSubspaceNeZeroPred44 α → (∀ s, e s ≠ 0) → (∀ s, wittSubspaceDef_416 (α s) ≤ h) →
    (∀ s, wittSubspaceDef_416 (e s) ≤ h) → Real.log |(discr K : ℝ)| ≤ D →
    (∀ m, (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0) →
    ∀ R : ℝ, (∃ s, ‖σ (α s)‖ = R) → (∀ s, ‖σ (α s)‖ ≤ R) →
    ∀ m, linearRecurrenceDef_124 A n (Module.finrank ℚ K) h D ≤ m →
      (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 ∧
      ((0 < (sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m).re ∧
          0 < (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m).re) ∨
        ((sumDef_274 (fun s => σ (e s)) (fun s => σ (α s)) m).re < 0 ∧
          (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0))

def IsArtinGaloisEqPred1974 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ, FinrankNormStruct → IsInjEqZeroPred4 → LogCardAbsStruct → SumStruct92 →
    IsWittSubspaceLePred78 A → DiscrLogNormStruct A

def FinrankSubmoduleAbsStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Fin n → K) (h : ℕ), (∀ j, μ j ≠ 0) →
    (∀ j, wittSubspaceDef_416 (μ j) ≤ h) →
    ∃ (r : ℕ) (b : Fin r → Fin n → ℤ),
      (∀ i j, |b i j| ≤ linearRecurrenceDef_194 n (Module.finrank ℚ K) h) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b i j) ^ m = 1) ∧
      ∀ c : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) →
        ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)

def IsArtinGaloisEqPred1174 : Prop := FinrankStruct32 → InfPlaceFinPlaceFinrankStruct14 → LogCardAbsStruct → FinrankSubmoduleAbsStruct

def PolyMatrixCoeffStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, wittSubspaceDef_416 (c i) ≤ h) →
    ∃ A : Matrix (Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (Polynomial K),
      (∀ a b, (A a b).natDegree ≤ linearRecurrenceDef_234 s D₀) ∧
      (∀ a b l, wittSubspaceDef_416 ((A a b).coeff l) ≤ polyMatrixDef s m D₀ h) ∧
      ∀ (u : ℂ) (x : Fin s → ℂ), (∀ j, x j ≠ 0) →
        (∀ j, x j ^ (linearRecurrenceDef_132 s D₀ : ℤ) - x j ^ (-(linearRecurrenceDef_132 s D₀ : ℤ)) =
          -u * ∑ i, (e i j : ℂ) * σ (c i) * prodDef_58 x (e i)) →
        ∀ a, ∑ b, ((A a b).map σ).eval u * prodDef_58 x (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) b) =
          sumDef_626 (fun i => σ (c i)) e x * prodDef_58 x (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a)

def PolyMatrixNormStruct : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ)) (y₀ : ℂ),
    (∀ ε : ℝ, 0 < ε → ∀ U : ℝ, ∃ u y : ℂ, U ≤ ‖u‖ ∧ ‖y - y₀‖ < ε ∧
      ((polyPolyMatrixDef A).map (Polynomial.evalRingHom y)).eval u = 0) →
    (polyPolyMatrixDef A).leadingCoeff.eval y₀ = 0

def PolyMatrixCardStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] (T hA : ℕ)
    (A : Matrix ι ι (Polynomial K)), (∀ a b, (A a b).natDegree ≤ T) →
    (∀ a b l, wittSubspaceDef_416 ((A a b).coeff l) ≤ hA) →
    (∀ i l, wittSubspaceDef_416 (((polyPolyMatrixDef A).coeff i).coeff l) ≤ linearRecurrenceDef_114 (Fintype.card ι) T hA) ∧
      ∀ i, ((polyPolyMatrixDef A).coeff i).natDegree ≤ Fintype.card ι

def FinrankAbsStruct2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, wittSubspaceDef_416 (c i) ≤ h) →
    (∀ x, IsNormEqPred x → (sumDef_626 (fun i => σ (c i)) e x).im = 0) →
    (∀ x, IsNormEqPred x → 0 ≤ (sumDef_626 (fun i => σ (c i)) e x).re) ∨
      ∃ x, IsNormEqPred x ∧ (sumDef_626 (fun i => σ (c i)) e x).re ≤
        -1 / (linearRecurrenceDef_18 (Module.finrank ℚ K) s m D₀ h : ℝ)

def IsArtinGaloisEqPred464 : Prop :=
  IsSumExistsPred150 → PolyMatrixCoeffStruct → PolyMatrixNormStruct → PolyMatrixCardStruct → PolyFinrankCoeffStruct →
    LogCardAbsStruct → FinrankAbsStruct2

def ArtinGaloisStruct416 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h : ℕ) (α e : Fin n → K) (R : ℝ),
    (∀ s, α s ≠ 0) → (∀ s, wittSubspaceDef_416 (α s) ≤ h) → (∀ s, wittSubspaceDef_416 (e s) ≤ h) →
    (∀ m, (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0) →
    (∃ m₁, (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) →
    ∀ N₀ : ℕ, ∃ m, N₀ ≤ m ∧ m < N₀ + linearRecurrenceDef_178 n (Module.finrank ℚ K) h ∧
      (normSumDef_4 (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0

def IsArtinGaloisEqPred38 : Prop :=
  FinrankStruct34 → FinrankSubmoduleAbsStruct → IsSubmoduleAbsIffPred12 → IsNormAbsExistsPred2 → FinrankAbsStruct2 →
    LogCardAbsStruct → ArtinGaloisStruct416

def IsComputableEqPred4 : Prop :=
  ∀ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (C : ℕ × ℕ → ℕ), Computable A → Computable C →
    Computable₂ (linearRecurrenceDef_170 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))) ∧
      Computable₂ (linearRecurrenceDef_22 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d)))

end Arithmetic2.Roth.Subspace2
