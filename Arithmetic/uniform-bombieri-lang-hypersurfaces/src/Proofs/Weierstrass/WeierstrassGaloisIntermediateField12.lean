module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3

@[expose] public section

namespace AuxNs3019.AuxNs6114

open aux_sym_4157 Real Module Matrix
open scoped Classical

def auxDef_7105 : Prop := weierstrassNumberFieldFinrankDef_17 (10 ^ 700) 120 ∧ weierstrassNumberFieldFinrankDef_5 (10 ^ 700) 120

variable {p : ℕ}

noncomputable def aux_sym_728 (Λ : PeriodPair) (a : Fin 2 → ZMod p) : ℂ :=
  ((a 0).val * Λ.ω₁ + (a 1).val * Λ.ω₂) / p

noncomputable def matrixComplexSumDef_6 [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * ∏ i, Λ.weierstrassP (z i + aux_sym_728 Λ (m i))

noncomputable def matrixZmodComplexDef_19 [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (v : Fin 2 → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (fun t : ℂ => matrixComplexSumDef_6 Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0

def AuxStruct253 (Λ : PeriodPair) : Prop := ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ ∧ |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2

def complexDef_535 (Λ : PeriodPair) : Prop :=
  ∀ α : ℂ, (∀ ω ∈ Λ.lattice, α * ω ∈ Λ.lattice) → ∃ n : ℤ, α = n

def auxDef_6928 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → complexDef_535 Λ → c ≠ 0 →
    (∀ a ∈ A, ∀ m, c (m + a) = c m) → 1 ≤ T → (∀ v, ∀ k < 10 * T, matrixZmodComplexDef_19 Λ c v k = 0) →
      Nat.card A * T ^ 2 ≤ (300 * p ^ 2) ^ 2 ∨ ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
        max (ν 0).natAbs (ν 1).natAbs ^ 2 *
          {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2

def matrixZmodPrimeDef_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (N T : ℕ) (l : ℝ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 3 ≤ p → 10 ^ 8 ≤ l → AuxStruct253 Λ →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ‖Λ.ω₁‖⁻¹ ≤ exp (l / 100) → (p : ℝ) ≤ exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 →
    N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N → (∀ i m, c i (m + 1) = c i m) → (∀ i m, ‖c i m‖ ≤ exp l) →
    (∀ b : Fin N → ℤ, (∀ i, |b i| ≤ 2 ^ T) → ∀ a ≤ T, ∀ k < T,
      matrixZmodComplexDef_19 Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k = 0 ∨
        exp (-(l ^ 2 * T / 10)) ≤ ‖matrixZmodComplexDef_19 Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k‖) →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ ∀ v, ∀ k < T, matrixZmodComplexDef_19 Λ (∑ i, (b i : ℂ) • c i) v k = 0

abbrev aux_sym_335 : Type := algebraicClosure ℚ ℂ

noncomputable def aux_sym_8280 (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : ℂ :=
  aux_sym_728 Λ h + aux_sym_728 Λ a

def weierstrassGaloisIntermediateFieldDef_12 (L : IntermediateField ℚ aux_sym_335) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 ∧ ((j : aux_sym_335) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3 ∧
  (∃ u v : L, ((u : aux_sym_335) : ℂ) = Λ.g₂ ∧ ((v : aux_sym_335) : ℂ) = Λ.g₃) ∧
  ∃ x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → aux_sym_335,
    (∀ h a, (x h a : ℂ) = Λ.weierstrassP (aux_sym_8280 Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (aux_sym_8280 Λ h a)) ∧
    ∀ σ ∈ L.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ h a,
      σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def matrixZmodDef_41 (ν : Fin 2 → ZMod p) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) := {a | ∃ t : ZMod p, ν ᵥ* a = t • ν}

def matrixZmodDef_17 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  {a | ∃ s t : ZMod p, a = s • 1 + t • J}

def matrixZmodDef_34 (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  (∃ ν, ν ≠ 0 ∧ A = matrixZmodDef_41 ν) ∨ ∃ J, AuxNs6298 J ∧ A = matrixZmodDef_17 J

noncomputable def aux_sym_226 (d : ℕ) (h : ℝ) (p : ℕ) : ℝ := 10 ^ 8 + 10 ^ 4 * d * (h + log p + 1)

def intermediateFieldNumberFieldMatrixDef_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), AuxStruct253 Λ → complexDef_535 Λ →
    matrixZmodDef_34 A → weierstrassGaloisIntermediateFieldDef_12 L j Λ A → (p : ℝ) ≤ aux_sym_226 (finrank ℚ L) (ht j) p ^ 30

end AuxNs3019.AuxNs6114
