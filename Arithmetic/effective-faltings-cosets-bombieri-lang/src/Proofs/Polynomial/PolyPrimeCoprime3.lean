module
public import Proofs.Polynomial.PolyPrimeLog4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

def polyDef_98 : Prop :=
  ∀ (f : ℤ[X]) (n X : ℕ), 1 ≤ n →
    |(polyFinsetCardDef_15 f n X : ℝ) - X * aux_sym_6625 f n / n| ≤ aux_sym_6625 f n

def AuxNs1475 : Prop :=
  ∀ (f : ℤ[X]) (a b : ℕ), a.Coprime b → aux_sym_6625 f (a * b) = aux_sym_6625 f a * aux_sym_6625 f b

def AuxNs1270 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + w * derivative f = C D

def AuxNs612 : Prop :=
  ∀ (f : ℤ[X]) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → aux_sym_6625 f p ≤ f.natDegree

def AuxNs6480 : Prop :=
  ∀ (f u w : ℤ[X]) (D : ℤ), u * f + w * derivative f = C D → ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
    ∀ j : ℕ, 1 ≤ j → aux_sym_6625 f (p ^ j) ≤ aux_sym_6625 f p

def AuxNs3562 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ k →
    ∃ C : ℕ, ∀ d : ℕ, Squarefree d → aux_sym_6625 f (d ^ k) ≤ C * f.natDegree ^ d.primeFactors.card

def AuxNs928 : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (r : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε

open scoped Classical in
def AuxNs6540 : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 → n.natAbs ≤ B →
    ∑ d ∈ Finset.Icc 1 B with ((d : ℕ) : ℤ) ^ k ∣ n, ArithmeticFunction.moebius d = if primeDef_131 k n then 1 else 0

open scoped Classical in
def finsetCardDef_33 : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 →
    {d ∈ Finset.Icc 1 B | Squarefree d ∧ ((d : ℕ) : ℤ) ^ k ∣ n}.card ≤ 2 ^ n.natAbs.primeFactors.card

def auxDef_7154 : Prop :=
  ∀ d Y Z : ℕ, 1 ≤ Y → Y < d → (∀ p ∈ d.primeFactors, p ≤ Z) → ∃ e, e ∣ d ∧ Y < e ∧ e ≤ Y * Z

def finsetSumDef_34 : Prop :=
  ∀ s : ℝ, 1 < s → ∃ C : ℝ, ∀ Y Z : ℕ, 1 ≤ Y → ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ C * (Y : ℝ) ^ (1 - s)

def polyFinsetSumDef_5 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (C ε : ℝ), 2 ≤ k → 0 < ε → ε < 1 →
    (∀ d : ℕ, Squarefree d → (aux_sym_6625 f (d ^ k) : ℝ) ≤ C * (d : ℝ) ^ ε) →
      ∃ C' : ℝ, ∀ Y : ℕ, 1 ≤ Y →
        |polySumDef_29 f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * aux_sym_6625 f (d ^ k) / (d : ℝ) ^ k| ≤
          C' * (Y : ℝ) ^ (1 + ε - k)

open scoped Classical in
def AuxNs1527 : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k → f ≠ 0 →
    |(polyFinsetCardDef_6 f k X : ℝ) - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * polyFinsetCardDef_15 f (d ^ k) X| ≤
      Y * f.natDegree + ∑ m ∈ Finset.Icc 1 X with
        (f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)),
        (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card

open scoped Classical in
def AuxNs5064 : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 2 ≤ k → 1 ≤ Y →
    {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)}.card ≤
      auxDef_3628 f X + ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, polyFinsetCardDef_15 f (e ^ 2) X

def AuxNs5659 : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * polyFinsetCardDef_15 f (d ^ k) X -
        X * ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * aux_sym_6625 f (d ^ k) / (d : ℝ) ^ k| ≤
      ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (aux_sym_6625 f (d ^ k) : ℝ)

def polyDef_165 : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 2 ≤ k → 0 < η → η ≤ 1 / 8 →
    (∃ C : ℝ, ∀ X : ℕ, (auxDef_3628 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ C : ℝ, ∀ X : ℕ, |(polyFinsetCardDef_6 f k X : ℝ) - polySumDef_29 f k * X| ≤ C * (X : ℝ) ^ (1 - η / 2)

open scoped Classical in
def AuxNs863 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∃ C : ℝ, ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

end aux_sym_5167.AuxNs6011
