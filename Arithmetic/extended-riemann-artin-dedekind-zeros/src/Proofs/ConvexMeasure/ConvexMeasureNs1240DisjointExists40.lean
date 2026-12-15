module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1164
import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraph134Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1240

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem disjoint_exists_lem_40 {I A : Finset CombinatoricsGraphNs16} {y : w.A.M.F} (hy : ConvexMeasureConeNs26 I y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset CombinatoricsGraphNs16) (u : w.A.M.F), dist y u ≤ ε ∧ Disjoint J (A \ I) ∧
      ∀ t, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F J) Unit (u.step t) := by
  classical
  obtain ⟨ConvexMeasureNs1902, u0, core_arithmetic_exists_lem_828, -, hw0⟩ := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_exists_lem_360 y hε
  obtain ⟨σ, hσ1, -, h_step_hyp_15418, hfix⟩ := PlacedTensorLiouville.disjoint_eq_lem_2 (ConvexMeasureNs1902 \ I) (A ∪ I)
  have log_height_finrank_log_le_lem_8 : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n := by
    intro n
    have h1 := hσ1 n
    obtain ⟨a, b⟩ := n
    rcases hs : σ (a, b) with ⟨a', b'⟩
    rw [hs] at h1
    simp only at h1
    subst h1
    rfl
  have h_eq_hyp_9790 : Renaming (CombinatoricsGraphSwapNs.combinatoricsGraphDef_408 σ log_height_finrank_log_le_lem_8) ((ConvexMeasureNs1902 \ I) ∪ (ConvexMeasureNs1902 \ I).image σ) :=
    CombinatoricsGraphSwapNs.combinatorics_graph_mem_lem_152 log_height_finrank_log_le_lem_8 (fun n hn => hfix n hn)
  let g : MatrixLinearNs370.convexMeasureDef_312 := ⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_408 σ log_height_finrank_log_le_lem_8, _, h_eq_hyp_9790⟩
  have h_step_hyp_5394 : Disjoint I ((ConvexMeasureNs1902 \ I) ∪ (ConvexMeasureNs1902 \ I).image σ) :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff,
      (h_step_hyp_15418.mono_right (fun x hx => by simp [hx])).symm⟩
  have hgy : g • y = y := hy g _ h_eq_hyp_9790 h_step_hyp_5394
  refine ⟨ConvexMeasureNs1902.image σ, g • u0, ?_, ?_, ?_⟩
  · calc dist y (g • u0) = dist (g • y) (g • u0) := by rw [hgy]
      _ = dist y u0 := dist_smul g y u0
      _ ≤ ε := core_arithmetic_exists_lem_828
  · rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_sdiff] at hnA
    by_cases h_ne_zero_hyp_884 : m ∈ I
    · have hm' : m ∉ (ConvexMeasureNs1902 \ I).image σ := fun h_step_hyp_32770 =>
        Finset.disjoint_left.1 h_step_hyp_15418 h_step_hyp_32770 (by simp [h_ne_zero_hyp_884])
      have : σ m = m := hfix m (by simp [h_ne_zero_hyp_884, hm'])
      exact hnA.2 (by rw [this]; exact h_ne_zero_hyp_884)
    · exact Finset.disjoint_left.1 h_step_hyp_15418
        (Finset.mem_image_of_mem σ (Finset.mem_sdiff.2 ⟨hm, h_ne_zero_hyp_884⟩)) (by simp [hnA.1])
  · intro t
    rw [convex_measure_mem_lem_412]
    exact CoreArithmeticNs170.Hom.abs_sum_exists_of_deg_lem _ (fun U hU => CoreArithmeticNs170.ConvexMeasureNs104.gen (convex_measure_mem_lem_92 (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_5960 log_height_finrank_log_le_lem_8 ConvexMeasureNs1902)
      (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_2784 log_height_finrank_log_le_lem_8 ConvexMeasureNs1902) hU)) (hw0 t)

end ArtinDedekindLSeries.ConvexMeasureNs1240
