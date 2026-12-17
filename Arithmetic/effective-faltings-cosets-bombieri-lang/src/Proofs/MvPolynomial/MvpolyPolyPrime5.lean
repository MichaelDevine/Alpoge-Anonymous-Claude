module
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

def primeDef_10 (k : ℕ) (m : ℤ) : Prop := m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ m

section h_step_26100

variable {n : ℕ}

def mvpolyEvalDef_3 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) | (q : ℤ) ∣ MvPolynomial.eval x F}

def mvpolyDef_12 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (mvpolyEvalDef_3 F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n)

def mvpolyPrimeProdDef (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, mvpolyDef_12 F k p

def mvpolyIInfDef (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, mvpolyPrimeProdDef F k z

open scoped Classical in
def mvpolyEvalDef_34 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | primeDef_10 k (MvPolynomial.eval x F)}

open scoped Classical in
def aux_sym_4560 (F : MvPolynomial (Fin n) ℤ) (z : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F}

def auxDef_13122 (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i : ℤ) : ℝ)

def mvpolyDef_233 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ, auxDef_13122 X η a b →
    |(mvpolyEvalDef_34 F k a b : ℝ) - mvpolyIInfDef F k * #(Icc a b)| ≤ δ * #(Icc a b)

def mvpolyDef_279 (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ,
    auxDef_13122 X η a b → (aux_sym_4560 F z a b : ℝ) ≤ δ * #(Icc a b)

end h_step_26100

def mvpolyPolyAevalDef_14 (f : ℤ[X]) : MvPolynomial (Fin 1) ℤ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f

def polyEvalDef_5 (f : ℤ[X]) (q : ℕ) : ℕ :=
  #{m ∈ range q | (q : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}

def polyPrimeIInfDef (f : ℤ[X]) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k)

open scoped Classical in
def polyEvalDef_12 (f : ℤ[X]) (k N H : ℕ) : ℕ :=
  #{m ∈ Ioc (N : ℤ) (N + H) | primeDef_10 k (f.eval m)}

def polyDef_27 (f : ℤ[X]) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(polyEvalDef_12 f k N H : ℝ) - polyPrimeIInfDef f k * H| ≤ δ * H

open scoped Classical in
def polyPrimeEvalDef_10 (f : ℤ[X]) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ (a : ℤ) (H : ℕ),
    -X ≤ (a : ℝ) → (a : ℝ) + H ≤ X → X ^ η ≤ H →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ δ * H

end AuxNs3019.AuxNs5030
