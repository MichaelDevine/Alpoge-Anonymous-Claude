module
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphLePart8
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart33
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart13

@[expose] public section

namespace Corollaries

theorem core_arithmetic_lt_lem_424 (hF : IsCoprimeSeparableNatDegExistsPred8) :
    ∃ k₀ : ℕ, ∀ n d k y l : ℕ, IsCoprimeLePred12 n d k y l → k < k₀ := by
  obtain ⟨k₁, h₁⟩ := combinatorics_graph_le_lem_712 hF
  obtain ⟨K₃, h₃⟩ := core_arithmetic_le_lem_1538
  obtain ⟨K₂, h₂⟩ := coprime_lt_lem_2
  refine ⟨max k₁ (max K₂ K₃), fun n d k y l h => ?_⟩
  by_contra hk
  rw [not_lt] at hk
  have hH := h₁ n d k y l h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with h_log_le_hyp_540 | h_log_le_hyp_540
  · obtain rfl : l = 2 := by omega
    have h2 := h₂ n d k y hn hd hnd hy hH
    have : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := h₃ n d k y l ⟨hn, hd, hnd, hl, hy⟩ h_log_le_hyp_540 hH
    have : K₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end Corollaries
