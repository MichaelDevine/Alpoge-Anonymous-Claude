module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

def IsMvpolyPolyPrimeNeZeroPred (k : ℕ) (m : ℤ) : Prop := m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ m

section h_step_hyp_29536

variable {n : ℕ}

def mvpolyPolyAbsDef_4 (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) | (q : ℤ) ∣ MvPolynomial.eval x F}

def mvpolyPolyMvpolyDef_12 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (mvpolyPolyAbsDef_4 F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n)

def mvpolyPolyPrimeDef_22 (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, mvpolyPolyMvpolyDef_12 F k p

def mvpolyPolyMvpolyDef_222 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, mvpolyPolyPrimeDef_22 F k z

open scoped Classical in
def mvpolyPolyAbsDef_34 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | IsMvpolyPolyPrimeNeZeroPred k (MvPolynomial.eval x F)}

open scoped Classical in
def cardDef_46 (F : MvPolynomial (Fin n) ℤ) (z : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F}

def IsPolynomialRingsLePred194 (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i : ℤ) : ℝ)

def IsMvpolyPolyAbsExistsPred46 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ, IsPolynomialRingsLePred194 X η a b →
    |(mvpolyPolyAbsDef_34 F k a b : ℝ) - mvpolyPolyMvpolyDef_222 F k * #(Icc a b)| ≤ δ * #(Icc a b)

def IsMvpolyPolyMvpolyExistsPred14 (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ,
    IsPolynomialRingsLePred194 X η a b → (cardDef_46 F z a b : ℝ) ≤ δ * #(Icc a b)

end h_step_hyp_29536

def mvpolyPolyDef_708 (f : ℤ[X]) : MvPolynomial (Fin 1) ℤ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f

def absDef_74 (f : ℤ[X]) (q : ℕ) : ℕ :=
  #{m ∈ range q | (q : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}

def primeProdDef_2 (f : ℤ[X]) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k)

open scoped Classical in
def absDef_158 (f : ℤ[X]) (k N H : ℕ) : ℕ :=
  #{m ∈ Ioc (N : ℤ) (N + H) | IsMvpolyPolyPrimeNeZeroPred k (f.eval m)}

def IsAbsExistsPred62 (f : ℤ[X]) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(absDef_158 f k N H : ℝ) - primeProdDef_2 f k * H| ≤ δ * H

open scoped Classical in
def IsPrimeAbsExistsPred4 (f : ℤ[X]) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ (a : ℤ) (H : ℕ),
    -X ≤ (a : ℝ) → (a : ℝ) + H ≤ X → X ^ η ≤ H →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ δ * H

end Corollaries.ArtinGaloisNs2296
