module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

private lemma combinatorics_graph_le_lem_2376 (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) :
    1 ≤ coreArithmeticDef_524 K d H k := by
  unfold coreArithmeticDef_524 coreArithmeticDef_1662 coreArithmeticDef_652
  omega

private lemma combinatorics_graph_lt_lem_462 {T : ℝ} (hT : 0 < T) :
    1 / (4 * T + 1) < 1 / (2 * T) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

open scoped Classical in
theorem combinatorics_graph_eq_lem_1524 : IsLinearRecurrenceEqPred94 := by
  intro h_step_hyp_61588 h_eq_hyp_8974 K hK f hf H hH k hk hloc N hN
  set T : ℝ := 4 ^ (k * coreArithmeticDef_1528 f.natDegree H) with h_step_hyp_60652
  have hT : 0 < T := by positivity
  have hN1 : 1 ≤ N := (combinatorics_graph_le_lem_2376 K _ _ _).trans hN
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbound := h_step_hyp_61588 K hK f hf H hH k hk 0 (4 * 4 ^ (k * coreArithmeticDef_1528 f.natDegree H)) N N
    hN (by simp) le_rfl
  have hc : 1 / (2 * T) ≤ primeProdDef_2 f k := by
    have := h_eq_hyp_8974 f hf H hH k hk hloc
    simpa [coreArithmeticDef_278, h_step_hyp_60652] using this
  have hb : ((4 * 4 ^ (k * coreArithmeticDef_1528 f.natDegree H) : ℕ) : ℝ) + 1 = 4 * T + 1 := by
    push_cast [h_step_hyp_60652]; ring
  rw [hb] at hbound
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (abs_le.mp hbound).1
  have val_fld_2332 := combinatorics_graph_lt_lem_462 hT
  have hpos : (0 : ℝ) < absDef_158 f k N N := by
    have h1 : (N : ℝ) / (4 * T + 1) = N * (1 / (4 * T + 1)) := by ring
    rw [h1] at polynomial_rings_le_of_mvpoly_poly_lem_152
    nlinarith
  have hcard : 0 < absDef_158 f k N N := by exact_mod_cast hpos
  unfold absDef_158 at hcard
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨m, hm.1.1, by linarith [hm.1.2], hm.2⟩

end Corollaries.ArtinGaloisNs2296
