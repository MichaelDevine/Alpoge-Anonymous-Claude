module
public import Proofs.MvPolynomial.MvpolyPrimeExp

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869
open aux_sym_5167.AuxNs6785.Pair

def finsetCardDef_75 (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, aux_sym_3072 x = n) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ C ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ))

def finsetCardDef_39 : Prop := ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, aux_sym_3072 x = m ∧ aux_sym_552 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def AuxNs5927 : Prop := ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ aux_sym_2433 : (Fin 3 → ℤ) → Fin 3 × Bool × ℤ × ℤ,
  (∀ x y : Fin 3 → ℤ, aux_sym_3072 x = m → aux_sym_3072 y = m → aux_sym_2433 x = aux_sym_2433 y → ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ 4 * ρ) ∧
    ∀ (r : ℝ) (S : Finset (Fin 3 → ℤ)), 0 ≤ r → (∀ x ∈ S, aux_sym_3072 x = m) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) → ((S.image aux_sym_2433).card : ℝ) ≤ 6 * (r / ρ + 2) ^ 2

def auxDef_2923 : Prop := AuxNs6130 → AuxNs5927 → finsetCardDef_39 → ∃ C : ℝ → ℝ, finsetCardDef_75 C

theorem aux_exists_lem_271 (divisors : AuxNs6130) (aux_sym_5798 : AuxNs5927) (small : finsetCardDef_39) (aux_sym_8227 : auxDef_2923) :
    ∃ C : ℝ → ℝ, finsetCardDef_75 C :=
  aux_sym_8227 divisors aux_sym_5798 small

end aux_sym_5167.AuxNs6785.AuxNs6869
