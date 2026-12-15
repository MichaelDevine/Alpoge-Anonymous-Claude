module
public import Proofs.LinearRecurrence.Subspace2LinearRecurrence

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def IsNormExistsPred8 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), IsNormEqPred x → ∀ η : ℝ, 0 < η → ∀ M : ℕ,
    ∃ p : ℕ, M ≤ p ∧ 0 < p ∧ ∀ j, ‖x j ^ p - 1‖ < η

def IsInjEqZeroPred4 : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ), Function.Injective z → (∀ m, (sumDef_274 e z m).im = 0) →
    ∀ (R : ℝ) (m : ℕ), (normSumDef_4 e z R m).im = 0

def FinrankNormStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (a b : K) (h : ℕ), a ≠ 0 → b ≠ 0 →
    wittSubspaceDef_416 a ≤ h → wittSubspaceDef_416 b ≤ h → ‖σ a‖ < ‖σ b‖ →
    ‖σ a‖ ≤ (1 - 1 / (linearRecurrenceDef_52 (Module.finrank ℚ K) h : ℝ)) * ‖σ b‖

def FinrankStruct32 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
    wittSubspaceDef_416 x < 1 / (linearRecurrenceDef_144 (Module.finrank ℚ K) : ℝ) → ∃ m : ℕ, 0 < m ∧ x ^ m = 1

def InfPlaceFinPlaceFinrankStruct14 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : K), y ≠ 0 →
    2 * (Module.finrank ℚ K : ℝ) * wittSubspaceDef_416 y =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)| + ∑ᶠ v : FinitePlace K, |Real.log (v y)|

def LogCardAbsStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      wittSubspaceDef_416 (∑ i ∈ S, x i) ≤ ∑ i ∈ S, wittSubspaceDef_416 (x i) + S.card * Real.log 2) ∧
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      wittSubspaceDef_416 (∏ i ∈ S, x i) ≤ ∑ i ∈ S, wittSubspaceDef_416 (x i)) ∧
    (∀ x : K, 0 ≤ wittSubspaceDef_416 x) ∧
    (∀ z : ℤ, wittSubspaceDef_416 (z : K) ≤ Real.log (|(z : ℝ)| + 1)) ∧
    (∀ (τ : K →+* K) (x : K), wittSubspaceDef_416 (τ x) = wittSubspaceDef_416 x) ∧
    ∀ (σ : K →+* ℂ) (x : K), ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * wittSubspaceDef_416 x)

def IsSubmoduleAbsIffPred12 : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℂ), IsNormEqPred ν → ∀ (r β : ℕ) (b : Fin r → Fin n → ℤ),
    (∀ i j, |b i j| ≤ β) →
    (∀ c : Fin n → ℤ, prodDef_58 ν c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)) →
    ∃ (s : ℕ) (B : Fin n → Fin s → ℤ) (y : Fin s → ℂ), s ≤ n ∧ IsNormEqPred y ∧
      (∀ j i, |B j i| ≤ linearRecurrenceDef_158 n β) ∧ (∀ j, ν j = prodDef_58 y (B j)) ∧
      ∀ x : Fin s → ℂ, IsNormEqPred x → ∀ c : Fin n → ℤ, prodDef_58 ν c = 1 →
        prodDef_58 (fun j => prodDef_58 x (B j)) c = 1

def IsNormAbsExistsPred2 : Prop :=
  ∀ (n : ℕ) (ν z : Fin n → ℂ), IsNormEqPred ν → IsNormEqPred z →
    (∀ c : Fin n → ℤ, prodDef_58 ν c = 1 → prodDef_58 z c = 1) →
    ∀ k κ : ℕ, 0 < k → 0 < κ →
    (∀ c : Fin n → ℤ, (∀ j, |c j| ≤ linearRecurrenceDef_128 n k) → prodDef_58 ν c ≠ 1 →
      1 / (κ : ℝ) ≤ ‖prodDef_58 ν c - 1‖) →
    ∀ N₀ : ℕ, ∃ q : ℕ, N₀ ≤ q ∧ q < N₀ + linearRecurrenceDef_210 n k κ ∧
      ∀ j, ‖ν j ^ q - z j‖ < 1 / (k : ℝ)

def IsSumExistsPred150 : Prop :=
  ∀ (s m : ℕ) (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ),
    (∀ x, IsNormEqPred x → (sumDef_626 c e x).im = 0) → ∀ (D : ℕ) (t : ℝ), 0 < t →
    ∃ x : Fin s → ℂ, IsNormEqPred x ∧
      (∀ y, IsNormEqPred y → (sumDef_626 c e x).re + t * sumDef_182 D x ≤
        (sumDef_626 c e y).re + t * sumDef_182 D y) ∧
      ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
        -(1 / (t * D)) * ∑ i, (e i j : ℂ) * c i * prodDef_58 x (e i)

def PolyFinrankCoeffStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (p : Polynomial K) (h : ℕ), p ≠ 0 →
    (∀ i, wittSubspaceDef_416 (p.coeff i) ≤ h) → ∀ y : ℂ, y ≠ 0 → (p.map σ).eval y = 0 →
    1 / (((p.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h)) ≤ ‖y‖

end Arithmetic2.Roth.Subspace2
