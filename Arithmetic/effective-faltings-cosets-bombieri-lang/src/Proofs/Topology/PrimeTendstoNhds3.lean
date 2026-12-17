module
public import Proofs.Finset.FinsetProd6

@[expose] public section

namespace aux_sym_5167.AuxNs3164

open aux_sym_4157 AuxNs3019 Filter Topology

def tendstoNhdsFilterDef_9 : Prop := ∀ A : ℝ, 0 < A → ∃ L : ℝ, Tendsto (finsetSumDef_153 A) atTop (𝓝 L)

noncomputable def auxDef_9466 (m : ℕ) : ℕ := sInf {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}

def AuxNs6030 : Prop :=
  ∀ m g : ℕ, 1 ≤ g →
    (auxDef_9466 m = g ↔ Squarefree (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ Squarefree (m + i))

def AuxNs5736 : Prop :=
  ∀ (A : ℝ) (N : ℕ),
    finsetSumDef_153 A N = (∑ m ∈ Finset.Icc 1 N with Squarefree m, (auxDef_9466 m : ℝ) ^ A) / N

def AuxNs2175 : Prop :=
  ∀ y t : ℕ, 1 ≤ t → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (y + i)) →
    (t : ℝ) ≤ 7 * ({i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ y + i}.ncard : ℝ)

def AuxNs6122 : Prop :=
  ∀ M q : ℕ, 0 < M → Squarefree q → q ^ 2 ∣ M → q * aux_sym_9553 M ≤ M

def auxDef_14267 : Prop :=
  ∀ m t : ℕ, 1 ≤ m → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) → t < m

def AuxNs5697 : Prop :=
  ∀ (J t : ℕ) (S : Finset ℕ), 1 ≤ J → J ^ 2 ≤ t → (∀ i ∈ S, 1 ≤ i ∧ i ≤ t) → (t : ℝ) ≤ 7 * S.card →
    ∃ b : ℕ, b + J ≤ t ∧ (J : ℝ) / 7 - 1 ≤ ((S.filter (fun i => b < i ∧ i ≤ b + J)).card : ℝ)

def finsetCardProdDef_2 : Prop :=
  ∀ (s : Finset ℕ) (k : ℕ), 4 * k ≤ s.card → (∀ p ∈ s, 1 ≤ p) →
    ∃ u ⊆ s, u.card = k ∧ (∏ p ∈ u, p) ^ 4 ≤ ∏ p ∈ s, p

def primeProdDef_6 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ x₀ t₀ : ℕ, ∀ x t m : ℕ, x₀ ≤ x → t₀ ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def AuxNs6389 : Prop :=
  AuxNs2175 → AuxNs6122 → finsetProdDef_28 → AuxNs5697 →
    finsetCardProdDef_2 → primeProdDef_6

def primeProdDef_8 : Prop :=
  ∀ (k : ℕ) (p a : Fin k → ℕ) (x L : ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ({n : ℕ | x ≤ n ∧ n ≤ x + L ∧ ∀ i, p i ^ 2 ∣ n + a i}.ncard : ℝ) ≤
      (L + 1) / ((∏ i, p i ^ 2 : ℕ) : ℝ) + 1

def AuxNs3058 : Prop :=
  ∀ y : ℝ, 1 ≤ y → ∀ T : Finset ℕ, (∀ m ∈ T, y < m) → ∑ m ∈ T, 1 / (m : ℝ) ^ 2 ≤ 2 / y

def auxDef_11179 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x t : ℕ, x₀ ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * x / (t : ℝ) ^ k

def AuxNs4627 : Prop :=
  primeProdDef_6 → auxDef_14267 → primeProdDef_8 → AuxNs3058 → auxDef_11179

def auxDef_370 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | x₀ ≤ m ∧ m ≤ N ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * N / (t : ℝ) ^ k

def AuxNs4384 : Prop := auxDef_11179 → auxDef_370

def tendstoNhdsFilterDef_3 : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) →
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop
      (𝓝 (({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q))

def tendstoNhdsFilterDef_4 : Prop :=
  ∀ P : ℕ → Prop, (∀ η : ℝ, 0 < η → ∃ (Q : ℕ → Prop) (δ : ℝ),
      Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard : ℝ) / N) atTop (𝓝 δ) ∧
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ (P m ↔ Q m)}.ncard : ℝ) ≤ η * N) →
    ∃ L : ℝ, Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop (𝓝 L)

def AuxNs3490 : Prop :=
  ∀ z g N : ℕ, 1 ≤ z →
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) ≤
      (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def tendstoNhdsFilterDef_11 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ δ : ℝ,
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) / N) atTop (𝓝 δ)

def AuxNs4965 : Prop :=
  AuxNs6030 → tendstoNhdsFilterDef_3 → tendstoNhdsFilterDef_4 → AuxNs3490 → tendstoNhdsFilterDef_11

def auxDef_3320 : Prop :=
  AuxNs5736 → AuxNs6030 → auxDef_370 → tendstoNhdsFilterDef_11 → tendstoNhdsFilterDef_9

end aux_sym_5167.AuxNs3164
