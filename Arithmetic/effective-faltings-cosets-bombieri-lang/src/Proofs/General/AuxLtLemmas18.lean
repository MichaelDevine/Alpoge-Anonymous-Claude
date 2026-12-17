module
public import Proofs.Prime.CoprimeFinsetCardLe2
public import Proofs.Prime.CoprimeFinsuppLe
public import Proofs.Prime.CoprimeSqrtFinsetLt

@[expose] public section

namespace AuxNs3019

theorem aux_lt_lem_647 (hF : polyDef_176) :
    ∃ k₀ : ℕ, ∀ n d k y l : ℕ, coprimeDef_18 n d k y l → k < k₀ := by
  obtain ⟨k₁, h₁⟩ := aux_le_lem_2442 hF
  obtain ⟨K₃, h₃⟩ := aux_le_lem_2258
  obtain ⟨K₂, h₂⟩ := coprime_lt_lem
  refine ⟨max k₁ (max K₂ K₃), fun n d k y l h => ?_⟩
  by_contra hk
  rw [not_lt] at hk
  have hH := h₁ n d k y l h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with h_step_27671 | h_step_27671
  · obtain rfl : l = 2 := by omega
    have h2 := h₂ n d k y hn hd hnd hy hH
    have : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := h₃ n d k y l ⟨hn, hd, hnd, hl, hy⟩ h_step_27671 hH
    have : K₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end AuxNs3019
