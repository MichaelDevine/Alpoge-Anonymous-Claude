module
public import Proofs.Prime.PrimeProd
public import Proofs.General.Sqrt3

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open Filter Topology

def auxDef_11285 : Prop := ∀ m : ℕ, 1 ≤ m → 1 ≤ auxDef_9466 m ∧ auxDef_9466 m ≤ m

def auxDef_12182 : Prop := auxDef_14267 → auxDef_11285

def finsetSumDef_62 : Prop :=
  ∀ (A : ℝ) (G N : ℕ),
    finsetSumDef_153 A N =
      (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
          ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ)) / N +
        (∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < auxDef_9466 m, (auxDef_9466 m : ℝ) ^ A) / N

def AuxNs2433 : Prop := AuxNs5736 → auxDef_11285 → finsetSumDef_62

def finsetSumDef_105 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ G N : ℕ, 1 ≤ G →
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ G < auxDef_9466 m, (auxDef_9466 m : ℝ) ^ A ≤
      (auxDef_6470 c (a + 2) : ℝ) ^ (a + 1) +
        2 ^ (a + 3) * (2 * (auxDef_2569 (a + 2) : ℝ)) * N / G

def AuxNs6313 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, auxDef_10327 c → AuxNs6030 → auxDef_11285 → AuxNs3058 →
    finsetSumDef_105 c

def auxDef_8964 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∀ j N N' : ℕ, finsetSumDef_64 c a j ≤ N →
    finsetSumDef_64 c a j ≤ N' → |finsetSumDef_153 A N - finsetSumDef_153 A N'| ≤ 1 / ((j : ℝ) + 1)

def AuxNs6507 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, finsetSumDef_62 → finsetSumDef_105 c → auxDef_7787 → auxDef_8964 c

def tendstoNhdsFilterDef_10 : Prop :=
  ∀ (u : ℕ → ℝ) (M : ℕ → ℕ),
    (∀ j N N' : ℕ, M j ≤ N → M j ≤ N' → |u N - u N'| ≤ 1 / ((j : ℝ) + 1)) →
      ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ ∀ j N : ℕ, M j ≤ N → |u N - L| ≤ 1 / ((j : ℝ) + 1)

def computableDef_9 : Prop :=
  ∀ c : ℕ → ℕ → ℕ, Computable₂ c → Computable₂ (finsetSumDef_64 c)

end aux_sym_5167.AuxNs3164.AuxNs3439
