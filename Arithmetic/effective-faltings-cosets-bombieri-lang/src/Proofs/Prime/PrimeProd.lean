module
public import Proofs.Prime.PrimeFinsetSum2

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

def primeProdDef_4 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t m : ℕ, auxDef_6470 c k ≤ x → auxDef_13462 k ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def AuxNs2953 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, finsetProdDef_30 c → AuxNs2175 → AuxNs6122 →
    AuxNs5697 → finsetCardProdDef_2 → primeProdDef_4 c

def auxDef_11429 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ x t : ℕ, auxDef_6470 c k ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      (auxDef_2569 k : ℝ) * x / (t : ℝ) ^ k

def AuxNs1554 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, primeProdDef_4 c → auxDef_14267 → primeProdDef_8 →
    AuxNs3058 → auxDef_11429 c

def auxDef_10327 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | auxDef_6470 c k ≤ m ∧ m ≤ N ∧ Squarefree m ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      2 * (auxDef_2569 k : ℝ) * N / (t : ℝ) ^ k

def auxDef_12844 : Prop := ∀ c : ℕ → ℕ → ℕ, auxDef_11429 c → auxDef_10327 c

end aux_sym_5167.AuxNs3164.AuxNs3439
