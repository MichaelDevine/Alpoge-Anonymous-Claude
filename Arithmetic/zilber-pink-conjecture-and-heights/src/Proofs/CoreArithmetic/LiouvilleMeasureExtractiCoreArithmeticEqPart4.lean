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
  obtain ⟨r, hr, hs⟩ := tensor_liouville_exists_lem_78 F
  have h0 : CombinatoricsGraphNs402 r := ⟨hs, hr.move, hr.log_card_sum_le_lem, hr.add⟩
  obtain ⟨ρ⟩ := r.core_arithmetic_eq_lem_7472
  obtain ⟨m⟩ := h0.combinatorics_graph_eq_lem_5990 ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (MatrixStruct102 r I I') := fun _ _ hd => core_arithmetic_nonempty_of_disjoint_lem hF hr h0 hd
  refine ⟨⟨m.W.N, h0.mass_2 m, m.F, h0.combinatorics_graph_eq_of_matrix_lem_96 m, h0.mvpoly_poly_abs_eq_lem m, h0.add' m, core_arithmetic_eq_lem_23380 h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E core_arithmetic_eq_lem_15176
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have matrix_eq_zero_lem_168 := tendsto_log_card_eq_lem h0 m w.A s ⟨fun i => ⟨(core_arithmetic_eq_lem_15176.1 i).1, (core_arithmetic_eq_lem_15176.1 i).2.1⟩, core_arithmetic_eq_lem_15176.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => combinatoricsGraphDef_650 (coreArithmeticDef_2422 F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L) polynomial_rings_prop_lem_16
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (combinatoricsGraphDef_104 r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [combinatoricsGraphDef_650]
    · have := ((hr.absDef_114 hF s I E core_arithmetic_eq_lem_15176 (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold combinatoricsGraphDef_650; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), combinatoricsGraphDef_650 (coreArithmeticDef_2422 F.toLogPlacedTensorCost (absDef_260 E j L)) s I j L ∈ U := by
    filter_upwards [inner, matrix_eq_zero_lem_168 (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end PlacedTensorLiouville.LiouvilleMeasureExtraction
