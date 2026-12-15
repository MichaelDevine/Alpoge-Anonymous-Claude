module
public import Proofs.CombinatoricsGraph.CorollariesMono4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart17
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart19

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

def monoDef_26 (c : ℕ) : ℕ := max (monoDef_4 c) (max IsCoprimeLtPred 64)

theorem mono_eq_lem_78 : Monotone monoDef_26 :=
  fun _ _ hab => max_le_max (mono_eq_lem_74 hab) le_rfl

theorem core_arithmetic_lt_lem_762 : Primrec monoDef_26 :=
  Primrec.nat_max.comp combinatorics_graph_le_lem_2696 (Primrec.const _)

theorem core_arithmetic_lt_lem_470 {K : ℕ → ℕ → ℕ → ℕ} (hK : IsCoprimeSeparableCoeffNeZeroPred2 K) {n d k y l : ℕ}
    (h : IsCoprimeLePred12 n d k y l) : k < monoDef_26 (K 30 (600 ^ 30) 1) := by
  by_contra hk
  rw [not_lt] at hk
  have hH := combinatorics_graph_lt_lem_506 hK h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with h_log_le_hyp_540 | h_log_le_hyp_540
  · obtain rfl : l = 2 := by omega
    have h2 := core_arithmetic_lt_of_coprime_lem        hn hd hnd hy hH
    have : IsCoprimeLtPred ≤          k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := core_arithmetic_lt_lem_434 ⟨hn, hd, hnd, hl, hy⟩ h_log_le_hyp_540 hH
    have : 64 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end Corollaries
