module
public import Proofs.Weierstrass.WeierstrassPrimeFilter

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 MeasureTheory

def auxDef_13563 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V → ∀ m : ℕ, 1 ≤ m → ∀ A b : ℤ,
    |(({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * aux_sym_2112 A B ∧
        ((σ * aux_sym_2112 A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - measureDef_7 σ V A / m| ≤ 2

def auxDef_2831 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V →
    (∀ a : ℝ, 0 ≤ measureDef_7 σ V a ∧ measureDef_7 σ V a ≤ V ^ ((1 : ℝ) / 2)) ∧
    ∃ c : ℝ, MonotoneOn (measureDef_7 σ V) (Set.Iic c) ∧ AntitoneOn (measureDef_7 σ V) (Set.Ici c)

def finsetSumDef_96 : Prop :=
  ∀ (g : ℝ → ℝ) (M c : ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ M) → MonotoneOn g (Set.Iic c) →
    AntitoneOn g (Set.Ici c) → ∀ m : ℕ, 1 ≤ m → ∀ a l r : ℤ,
      |∑ A ∈ Finset.Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Finset.Icc l r, g A) / m| ≤ 4 * M

def auxDef_4601 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V Z : ℝ, 1 ≤ V → V ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ,
    |(({q : ℤ × ℤ | q ∈ auxDef_12425 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) :
        ℝ) - measureDef_10 σ * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def auxDef_13052 : Prop :=
  auxDef_13563 → auxDef_2831 → finsetSumDef_96 → measureFinsetSumDef_2 → measureDef_14 → measureEnnrealDef_2 →
    auxDef_2711 → auxDef_4601

def cardDef_6 : Prop :=
  ∀ V Z : ℝ, 0 < V → V ≤ Z → 1 ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ, ∀ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ aux_sym_2112 q.1 q.2 ≠ 0 ∧ ((|aux_sym_2112 q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]) →
    |(S.card : ℝ) - auxDef_3035 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      16 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def AuxNs2357 : Prop := auxDef_4601 → measureDef_14 → cardDef_6

def AuxNs5659 : Prop :=
  ∀ (m k l : ℕ) (φ : ℤ → ℤ → ℝ), auxDef_2930 m φ →
    ∑ a ∈ Finset.range (m * k), ∑ b ∈ Finset.range (m * l), φ a b =
      k * l * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b

def coprimeDef_24 : Prop :=
  ∀ (m n : ℕ) (φ ψ : ℤ → ℤ → ℝ), 1 ≤ m → 1 ≤ n → m.Coprime n → auxDef_2930 m φ →
    auxDef_2930 n ψ →
    finsetSumDef_74 (m * n) (fun A B => φ A B * ψ A B) = finsetSumDef_74 m φ * finsetSumDef_74 n ψ

def primeDef_8 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n ≤ M →
    finsetSumDef_74 (p ^ M) (fun A B => aux_sym_9688 (auxDef_7820 p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ n

def auxDef_5565 : Prop := AuxNs5659 → primeDef_8

def auxDef_8089 : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ i j M : ℕ, i ≤ M → j ≤ M →
    finsetSumDef_74 (p ^ M) (fun A B => aux_sym_9688 (auxDef_14049 p i j A B)) = 1 / (p : ℝ) ^ (i + j)

def primeDef_41 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n + 6 ≤ M →
    finsetSumDef_74 (p ^ M) (fun A B => aux_sym_9688 (auxDef_8618 p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (n + 5)

def auxDef_9825 : Prop := AuxNs5659 → primeDef_8 → primeDef_41

def auxDef_7359 : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ k M : ℕ, k ≤ M →
    finsetSumDef_74 (p ^ M)
        (fun A B => aux_sym_9688 (aux_sym_5260 p A B ∧ (p : ℤ) ^ k ∣ aux_sym_2112 A B)) ≤
      (p : ℝ) ^ 12 / (p : ℝ) ^ k

def finsetSumProdDef_5 : Prop :=
  ∀ (R : Type) [CommSemiring R] (g : ℕ → ℕ → R), (∀ p, g p 0 = 1) → ∀ M : ℕ, M ≠ 0 →
    ∑ n ∈ M.divisors, n.factorization.prod g =
      ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e

end AuxNs3019.AuxNs531
