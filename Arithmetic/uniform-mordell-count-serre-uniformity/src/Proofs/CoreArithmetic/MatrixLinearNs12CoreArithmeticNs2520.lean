module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix
open scoped MatrixGroups

def CoreArithmeticNs2520 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ matrixZmodMatrixDef_20 J, ∀ g' ∈ matrixZmodMatrixDef_20 J, g 0 0 = g' 0 0 → g 1 0 = g' 1 0 → g = g'

def IsMatrixDetPrimeNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    J 1 0 ≠ 0 → ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ((matrixZmodMatrixDef_20 J).filter fun g => a * g 0 0 + b = c * g 1 0).card ≤ 4

def CoreArithmeticNs2950 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ ν : ZMod p → Fin 3 → ZMod p,
    (∀ t, ν t ≠ 0 ∧ ν t ⬝ᵥ ν t = 0) ∧ ∀ t t' (a : ZMod p), t ≠ t' → ν t' ≠ a • ν t

def CoreArithmeticNs728 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ u₁ tensorLiouvilleDef_56 u₃ : Fin 3 → ZMod p, u₁ ⬝ᵥ u₁ = 0 → tensorLiouvilleDef_56 ⬝ᵥ tensorLiouvilleDef_56 = 0 →
    u₃ ⬝ᵥ u₃ = 0 → (∀ a : ZMod p, tensorLiouvilleDef_56 ≠ a • u₁) → (∀ a : ZMod p, u₃ ≠ a • u₁) →
      (∀ a : ZMod p, u₃ ≠ a • tensorLiouvilleDef_56) → ∀ a b : ZMod p, u₃ ≠ a • u₁ + b • tensorLiouvilleDef_56

def IsPrimeCardZmodExistsPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 10 ^ 4 ≤ p → ∀ V : Finset (Fin 3 → ZMod p), V.card ≤ 36 →
    ∃ ν ν' : Fin 3 → ZMod p, ν ≠ 0 ∧ ν ⬝ᵥ ν = 0 ∧ ν ⬝ᵥ ν' = 0 ∧ ν' ⬝ᵥ ν' ≠ 0 ∧
      (∀ w : Fin 3 → ZMod p, w ⬝ᵥ ν = 0 → w ⬝ᵥ ν' = 0 → ∃ l : ZMod p, w = l • ν) ∧
      ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, ν ≠ a • v + b • v'

def MatrixLinearNs940 : Prop := CoreArithmeticNs2950 → CoreArithmeticNs728 → IsPrimeCardZmodExistsPred2

def IsMatrixDetPrimeNeZeroPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ matrixZmodMatrixDef_20 J, ∀ g' ∈ matrixZmodMatrixDef_20 J, ∀ v v' : Fin 3 → ZMod p, v ⬝ᵥ v ≠ 0 →
      v' ⬝ᵥ v' = v ⬝ᵥ v → g 1 0 ≠ 0 → g' 1 0 ≠ 0 → g 0 0 / g 1 0 = g' 0 0 / g' 1 0 →
        (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' → (g' = g ∧ v' = v) ∨ (g' = -g ∧ v' = -v)

def CoreArithmeticNs284 : Prop := CoreArithmeticNs2520 → IsMatrixDetPrimeNeZeroPred2

def IsPrimeCardSumEqZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (ι : Type) (S : Finset ι)
    (f a b : ι → ZMod p) (c : ι → K) (R : ℕ), ψ ≠ 1 → (R + 1) ^ 2 ^ R < p →
    (∀ i ∈ S, ∀ j ∈ S, f i = f j → a i = a j → b i = b j → i = j) →
    (∀ z : ZMod p, (S.filter fun i => f i = z).card ≤ R) →
    (∀ s t : ZMod p, ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) = 0) → ∀ i ∈ S, c i = 0

def IsCoreArithmeticEqPred670 : Prop := CombinatoricsGraphNs78 → IsPrimeCardSumEqZeroPred

def IsMatrixDetPrimeNeZeroPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → abelianHeightsDef_344 ≤ p →
    J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → s ⊆ matrixZmodMatrixDef_20 J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def CombinatoricsGraphNs84 : Prop :=
  IsMatrixDetPrimeNeZeroPred → IsPrimeCardZmodExistsPred2 → IsMatrixDetPrimeNeZeroPred2 → IsPrimeCardSumEqZeroPred → IsMatrixDetPrimeNeZeroPred6

end Arithmetic2.Variants.MatrixLinearNs12
