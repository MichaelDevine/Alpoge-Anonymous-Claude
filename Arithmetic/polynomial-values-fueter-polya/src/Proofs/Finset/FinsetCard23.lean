module
public import Proofs.Finset.FinsetCard24

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs6869
open aux_sym_5167.AuxNs6785.Pair

def finsetCardDef_44 (m₀ : ℝ → ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ m ≥ m₀ δ, ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, aux_sym_3072 x = m ∧ aux_sym_552 x = 1) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ i, ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ) ≤ m) → (S.card : ℝ) ≤ (m : ℝ) ^ δ

def auxDef_13940 (m₀ : ℝ → ℕ) (ε : ℝ) : ℝ := 204 * auxDef_2057 (ε / 8) * (2 * m₀ (ε / 8) + 1) ^ 3

def finsetCardDef_56 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ r ≥ (0 : ℝ), ∀ S : Finset (Fin 3 → ℤ),
  (∀ x ∈ S, aux_sym_3072 x = m) → (∀ x ∈ S, ∀ y ∈ S, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r) →
    (S.card : ℝ) ≤ K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (1 + r ^ 2 / √(m : ℝ))

def auxDef_4061 : Prop := AuxNs6130 → AuxNs5927 → ∀ m₀, finsetCardDef_44 m₀ → finsetCardDef_75 (auxDef_13940 m₀)

def auxDef_7420 : Prop := ∀ m₀, finsetCardDef_75 (auxDef_13940 m₀) → finsetCardDef_56 fun n => ⌈auxDef_13940 m₀ (1 / (n + 1))⌉₊

theorem aux_lem_8189 (divisors : AuxNs6130) (aux_sym_5798 : AuxNs5927) (m₀ : ℝ → ℕ) (small : finsetCardDef_44 m₀)
    (aux_sym_9494 : auxDef_4061) (aux_sym_4421 : auxDef_7420) : finsetCardDef_56 fun n => ⌈auxDef_13940 m₀ (1 / (n + 1))⌉₊ :=
  aux_sym_4421 m₀ (aux_sym_9494 divisors aux_sym_5798 m₀ small)

end aux_sym_5167.AuxNs6785.AuxNs6869
