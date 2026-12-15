module

public import Proofs.LinearRecurrence.CorollariesSeparableLePred6

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial Finset

open scoped Classical in
private lemma card_le_of_abs_lem_6 {f : ℤ[X]} {k : ℕ}
    (hfin : {m : ℤ | IsMvpolyPolyPrimeNeZeroPred k (f.eval m)}.Finite) (N H : ℕ) :
    absDef_158 f k N H ≤ hfin.toFinset.card := by
  unfold absDef_158
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm
  simpa using hm.2

theorem combinatorics_graph_lt_lem_290 : IsLinearRecurrenceEqPred202 := by
  intro h_step_hyp_61588 hpos f hf k hk hloc
  have hc : 0 < primeProdDef_2 f k := (hpos f hf k hk).2 hloc
  by_contra hinf
  have hfin : {m : ℤ | IsMvpolyPolyPrimeNeZeroPred k (f.eval m)}.Finite := Set.not_infinite.mp hinf
  obtain ⟨N₀, hN₀⟩ := h_step_hyp_61588 f hf k hk 1 one_pos (primeProdDef_2 f k / 2) (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (hfin.toFinset.card : ℝ) / primeProdDef_2 f k)
  set N := max N₀ M with hN
  have hbound := hN₀ N N (le_max_left _ _) (by rw [Real.rpow_one]) le_rfl
  have h_card_hyp_132 : (absDef_158 f k N N : ℝ) ≤ hfin.toFinset.card := by
    exact_mod_cast card_le_of_abs_lem_6 hfin N N
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ M
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (abs_le.mp hbound).1
  rw [div_lt_iff₀ hc] at hM
  nlinarith

end Corollaries
