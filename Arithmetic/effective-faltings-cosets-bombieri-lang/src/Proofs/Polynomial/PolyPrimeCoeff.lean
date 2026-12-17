module
public import Proofs.NumberField.NumberFieldMvpolyPoly77
public import Proofs.Polynomial.PolyPrimeCoprime4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly116

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

def auxDef_6557 : Prop := ∀ n t : ℕ, 2 ≤ n → ∃ A : ℝ, 0 ≤ A ∧ polyLogCoeffDef n (1 / ((t : ℝ) + 1)) A

def polyDef_113 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → polySumDef_29 f k = AuxNs3019.AuxNs2755.polyIInfDef f k

def auxDef_13208 : Prop := ∀ n : ℤ, Squarefree n ↔ primeDef_131 2 n

def AuxNs1171 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 → ∀ k : ℕ, 2 ≤ k → ∀ X : ℕ,
    (polyFinsetCardDef_6 f k X : ℝ) = polySumDef_29 f k * X

def AuxNs4297 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 →
    (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
      {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def polyPrimeEvalDef_20 : Prop :=
  ∀ f : ℤ[X], (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) → polyPrimeEvalDef_14 f

def polyCoeffDef_26 : Prop :=
  auxDef_6557 → ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * AuxNs3019.aux_decl_911 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤
          H ^ A * (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ)

def AuxNs6133 : Prop := auxDef_6557 → AuxNs3019.auxDef_917

end aux_sym_5167.AuxNs6011
