module
public import Proofs.Polynomial.PolyPrimeFinset4
public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

namespace AuxNs3019

open Polynomial AuxNs5030

def auxDef_7969 (K : ℕ → ℕ → ℕ → ℕ) (d H : ℕ) : ℕ :=
  2 * auxDef_2377 K d H 2 + 4

def aux_sym_2973 (d H : ℕ) : ℕ := 16 * 4 ^ (2 * auxDef_7246 d H)

open scoped Classical in
def polyPrimeFinsetDef_7 (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) → ∀ N : ℕ, N₀ f.natDegree H ≤ N →
      (N : ℝ) / D f.natDegree H ≤
        ((Finset.Icc 1 N).filter fun n : ℕ ↦ primeDef_10 2 (f.eval (n : ℤ))).card

def polyPrimeFinsetDef (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
        (N : ℝ) / D f.natDegree H ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
          ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def auxDef_2410 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, polyCoeffDef_46 (auxDef_7861 K) →
    polyPrimeCoeffDef_2 →
      polyPrimeFinsetDef (auxDef_7969 K) fun d H ↦ d * aux_sym_2973 d H

def auxDef_4960 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, polyCoeffDef_46 (auxDef_7861 K) →
    polyPrimeCoeffDef_2 →
      polyPrimeFinsetDef_7 (auxDef_7969 K) aux_sym_2973

def auxDef_5777 : Prop :=
  ∀ N₀ D : ℕ → ℕ → ℕ, polyPrimeFinsetDef_7 N₀ D →
    polyPrimeFinsetDef N₀ fun d H ↦ d * D d H

theorem aux_lem_18306 (hL : auxDef_4960)
    (hQ : auxDef_5777) : auxDef_2410 :=
  fun K hI hD ↦ hQ _ _ (hL K hI hD)

end AuxNs3019
