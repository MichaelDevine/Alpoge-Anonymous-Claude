module
public import Proofs.MvPolynomial.MvpolyPrimeSum
import all Proofs.WittVector.WittMvpolySubmodule34

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs3439
open aux_sym_4249.AuxNs4096.aux_sym_9450

theorem aux_lem_16768 : mvpolyPrimeSumDef_4 := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_28 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_step_36383.trans_le hN), aux_sym_9444.aux_sym_8657 (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    change max N₁ (auxDef_521 S ((N₁ + 1) * N₁)) < p at hp
    change ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ max N₁ (auxDef_521 S ((N₁ + 1) * N₁)) ∧ _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_28 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_step_36383.trans_le hN)), aux_sym_9444.aux_sym_8657 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have aux_sym_7560 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := aux_lem_33034 aux_sym_7560 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h_step_51736, hS'⟩ := aux_sym_9444.sum_le_lem_215 h0 aux_sym_7560 hS
    obtain ⟨h, δ, hh, hδ, h_step_22942, hb⟩ := ih ((N₁ + 1) * N₁) p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h_step_51736 hS' hQ'
      hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right h_step_22942, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← eq_of_mvpoly_lem_255 hle h_step_51736 h, h2]
    exact aux_le_lem_845 hD (aux_mem_lem_2607 hle hb)

end aux_sym_5167.aux_sym_10678.AuxNs3439
