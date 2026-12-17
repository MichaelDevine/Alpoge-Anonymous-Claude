module
public import Proofs.Polynomial.PolyPrimeLog4
public import Proofs.General.AuxLemmas1115
public import Proofs.General.AuxLemmas1155

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

def polyCoeffDef_47 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * AuxNs3019.aux_decl_911 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ)

def polyCoeffDef_9 (E : ℕ → ℕ → ℕ) : Prop :=
  ∀ q n : ℕ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = q → ∀ H : ℕ, 2 ≤ H →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ a b : ℤ, IsCoprime a b → b * AuxNs3019.aux_decl_911 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ E q n * (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ)

def auxDef_6347 (T : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ := 3 * q * T (q + 1) n

end aux_sym_5167.AuxNs6011.AuxNs3439
