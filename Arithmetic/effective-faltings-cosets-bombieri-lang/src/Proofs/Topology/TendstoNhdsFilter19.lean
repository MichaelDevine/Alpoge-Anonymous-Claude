module
public import Proofs.Prime.PrimeFinsetSum2

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open Filter Topology

def tendstoNhdsFilterDef_6 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (finsetSumDef_153 A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, finsetSumDef_64 c a j ≤ N → |finsetSumDef_153 A N - L| ≤ 1 / ((j : ℝ) + 1)

end aux_sym_5167.AuxNs3164.AuxNs3439
