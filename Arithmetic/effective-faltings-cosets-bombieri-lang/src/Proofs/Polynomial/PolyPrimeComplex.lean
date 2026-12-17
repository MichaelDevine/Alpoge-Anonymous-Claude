module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly2

@[expose] public section

namespace AuxNs482

open aux_sym_4157 AuxNs3019 Polynomial

def auxDef_907 (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, aux_sym_6738 d (1 / ((n : ℝ) + 1)) (A d n)

def logDef_115 (c : ℝ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def coeffDef_28 (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ polyDef_22 ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → auxDef_426 n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def polyPrimeComplexDef_2 (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ polyDef_22 ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      auxDef_426 n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def polyComplexCoeffDef (k H c : ℕ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ k → (∀ i, |f.coeff i| ≤ (H : ℤ)) → 2 ≤ (f.rootSet ℂ).ncard →
    ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def auxDef_13851 (C : ℕ → ℕ) : Prop := ∀ d, numberFieldFinrankLogDef_107 d (C d)

def auxDef_7412 (C : ℕ → ℕ) : Prop := ∀ d, numberFieldFinrankLogDef_41 d (C d)

def auxDef_7967 (C : ℕ → ℕ) : Prop := ∀ d, numberFieldFinrankLogDef_44 d (C d)

def auxDef_9162 (C : ℕ → ℕ) : Prop := ∀ d, numberFieldFinrankLogDef_94 d (C d)

def auxDef_6597 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 3 ≤ k → numberFieldPolyFinrankDef_61 d k {2} (C d k)

def auxDef_8882 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 2 ≤ k → numberFieldPolyFinrankDef_61 d k {m | 3 ≤ m} (C d k)

def auxDef_9658 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d n N : ℕ, ∀ ε : ℝ, 3 ≤ n → 1 / ((N : ℝ) + 1) ≤ ε → numberFieldPolyFinrankDef_22 d n ε (C d n N)

def auxDef_5150 (C : ℕ → ℕ) : Prop := ∀ d, numberFieldFinrankLogDef_26 d (C d)

def auxDef_2528 (c : ℕ) : Prop := logDef_115 c

def auxDef_10317 (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → coeffDef_28 n (C n)

def auxDef_5987 (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → polyPrimeComplexDef_2 n (C n)

def auxDef_1324 (C : ℕ → ℕ → ℕ) : Prop := ∀ k H, polyComplexCoeffDef k H (C k H)

end AuxNs482
