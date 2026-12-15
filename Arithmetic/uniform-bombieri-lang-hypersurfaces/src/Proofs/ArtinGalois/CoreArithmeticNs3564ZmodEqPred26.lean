module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564

open AbcStatement Real Module Matrix
open scoped Classical

def IsZmodEqPred26 : Prop := FinrankPrimeStruct2 (10 ^ 700) 120 ∧ FinrankPrimeStruct (10 ^ 700) 120

variable {p : ℕ}

noncomputable def polynomialRingsDef_88 (Λ : PeriodPair) (a : Fin 2 → ZMod p) : ℂ :=
  ((a 0).val * Λ.ω₁ + (a 1).val * Λ.ω₂) / p

noncomputable def matrixSumMatrixDef_6 [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * ∏ i, Λ.weierstrassP (z i + polynomialRingsDef_88 Λ (m i))

noncomputable def matrixZmodDef_36 [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (v : Fin 2 → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (fun t : ℂ => matrixSumMatrixDef_6 Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0

def ArtinGaloisNs2306 (Λ : PeriodPair) : Prop := ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ ∧ |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2

def IsArtinGaloisExistsPred470 (Λ : PeriodPair) : Prop :=
  ∀ α : ℂ, (∀ ω ∈ Λ.lattice, α * ω ∈ Λ.lattice) → ∃ n : ℤ, α = n

def IsPrimeSuppAbsExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → IsArtinGaloisExistsPred470 Λ → c ≠ 0 →
    (∀ a ∈ A, ∀ m, c (m + a) = c m) → 1 ≤ T → (∀ v, ∀ k < 10 * T, matrixZmodDef_36 Λ c v k = 0) →
      Nat.card A * T ^ 2 ≤ (300 * p ^ 2) ^ 2 ∨ ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
        max (ν 0).natAbs (ν 1).natAbs ^ 2 *
          {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2

def IsMatrixPrimeNormLePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (N T : ℕ) (l : ℝ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 3 ≤ p → 10 ^ 8 ≤ l → ArtinGaloisNs2306 Λ →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ‖Λ.ω₁‖⁻¹ ≤ exp (l / 100) → (p : ℝ) ≤ exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 →
    N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N → (∀ i m, c i (m + 1) = c i m) → (∀ i m, ‖c i m‖ ≤ exp l) →
    (∀ b : Fin N → ℤ, (∀ i, |b i| ≤ 2 ^ T) → ∀ a ≤ T, ∀ k < T,
      matrixZmodDef_36 Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k = 0 ∨
        exp (-(l ^ 2 * T / 10)) ≤ ‖matrixZmodDef_36 Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k‖) →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ ∀ v, ∀ k < T, matrixZmodDef_36 Λ (∑ i, (b i : ℂ) • c i) v k = 0

abbrev Algebraic2 : Type := algebraicClosure ℚ ℂ

noncomputable def matrixZmodZmodDef_12 (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : ℂ :=
  polynomialRingsDef_88 Λ h + polynomialRingsDef_88 Λ a

def IsMatrixZmodPropPred4 (L : IntermediateField ℚ Algebraic2) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 ∧ ((j : Algebraic2) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3 ∧
  (∃ u v : L, ((u : Algebraic2) : ℂ) = Λ.g₂ ∧ ((v : Algebraic2) : ℂ) = Λ.g₃) ∧
  ∃ x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic2,
    (∀ h a, (x h a : ℂ) = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a)) ∧
    ∀ σ ∈ L.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ h a,
      σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def IsMatrixAbsZmodExistsPred2 (ν : Fin 2 → ZMod p) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) := {a | ∃ t : ZMod p, ν ᵥ* a = t • ν}

def IsMatrixAbsZmodExistsPred (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  {a | ∃ s t : ZMod p, a = s • 1 + t • J}

def IsMatrixZmodExistsPred (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  (∃ ν, ν ≠ 0 ∧ A = IsMatrixAbsZmodExistsPred2 ν) ∨ ∃ J, MatrixLinearNs2686 J ∧ A = IsMatrixAbsZmodExistsPred J

noncomputable def tensorLiouvilleDef_6 (d : ℕ) (h : ℝ) (p : ℕ) : ℝ := 10 ^ 8 + 10 ^ 4 * d * (h + log p + 1)

def IsFinrankMatrixPrimeLePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), ArtinGaloisNs2306 Λ → IsArtinGaloisExistsPred470 Λ →
    IsMatrixZmodExistsPred A → IsMatrixZmodPropPred4 L j Λ A → (p : ℝ) ≤ tensorLiouvilleDef_6 (finrank ℚ L) (ht j) p ^ 30

end Corollaries.CoreArithmeticNs3564
