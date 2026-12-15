module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiLogCardSumPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphEventuallyPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNonemptyPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticDisjointPart2
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiIntegrableExpIntegralPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart6

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

theorem core_arithmetic_eq_lem_20460 (F : Flat) (hF : F.WittSubspaceNs908) : Nonempty (TensorLiouvilleNs128 F) := by
  obtain ⟨r, hr, h_coeff_eq_hyp_48⟩ := tensor_liouville_exists_lem_78 F
  have h0 : CombinatoricsGraphNs402 r := ⟨h_coeff_eq_hyp_48, hr.move, hr.log_card_sum_le_lem, hr.add⟩
  obtain ⟨ρ⟩ := r.core_arithmetic_eq_lem_7472
  obtain ⟨m⟩ := h0.combinatorics_graph_eq_lem_5990 ρ
  refine ⟨⟨m.W.N, h0.mass_2 m, m.F, h0.combinatorics_graph_eq_of_matrix_lem_96 m, h0.mvpoly_poly_abs_eq_lem m, h0.add' m,
    core_arithmetic_eq_lem_23380 h0 m fun _ _ hd => core_arithmetic_nonempty_of_disjoint_lem hF hr h0 hd, ?_⟩⟩
  intro σ κ _ _ _ s I E hs U hU
  obtain ⟨w⟩ := core_arithmetic_nonempty_of_disjoint_lem hF hr h0 (disjoint_empty_right I)
  obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
  refine mem_of_superset (eventually_curry_iff.2 ?_) (Set.preimage_mono hVU)
  filter_upwards [tendsto_log_card_eq_lem h0 m w.A s ⟨fun i => ⟨(hs.1 i).1, (hs.1 i).2.1⟩, hs.2⟩
    (hV.mem_nhds hmem), eventually_gt_atTop 0] with L hL h_le_hyp_4022
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hL
    exact .of_forall fun j => by simpa [combinatoricsGraphDef_650] using hL
  have t := ((hr.absDef_114 hF s I E hs (Nat.cast_pos.2 h_le_hyp_4022)).sub_const
    ((L : ℝ) * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
  rw [← mul_sub] at t
  exact (t.congr fun j => by simp only [combinatoricsGraphDef_650]; ring) (hV.mem_nhds hL)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
