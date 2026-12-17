module
public import Proofs.WittVector.WittNumberFieldMvpoly21
public import Proofs.NumberField.NumberFieldPolyFinrank3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

def primeDef_131 (k : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ n

open scoped Classical in
def polyFinsetCardDef_6 (f : ℤ[X]) (k X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | primeDef_131 k (f.eval ((m : ℕ) : ℤ))}.card

def aux_sym_6625 (f : ℤ[X]) (n : ℕ) : ℕ := {x ∈ Finset.range n | (n : ℤ) ∣ f.eval ((x : ℕ) : ℤ)}.card

def polyFinsetCardDef_15 (f : ℤ[X]) (n X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card

def polySumDef_29 (f : ℤ[X]) (k : ℕ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * aux_sym_6625 f (d ^ k) / (d : ℝ) ^ k

def polyPrimeEvalDef_15 (f : ℤ[X]) (m : ℕ) : Prop :=
  f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ)

open scoped Classical in
def auxDef_3628 (f : ℤ[X]) (X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | polyPrimeEvalDef_15 f m}.card

def prodDef_37 (f : ℤ[X]) (S : Finset ℤ) : ℤ[X] := ∏ s ∈ S, f.comp (X + C s)

def polyLogCoeffDef (n : ℕ) (δ A : ℝ) : Prop :=
  ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
    (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * AuxNs3019.aux_decl_911 g a b ≠ 0 →
      A * (1 + B) ≤ Real.log (max |(a : ℝ)| |(b : ℝ)|) →
        ((n : ℝ) - 1 - δ) * Real.log (max |(a : ℝ)| |(b : ℝ)|) ≤
          Real.log (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 g a b).natAbs)

end aux_sym_5167.AuxNs6011
