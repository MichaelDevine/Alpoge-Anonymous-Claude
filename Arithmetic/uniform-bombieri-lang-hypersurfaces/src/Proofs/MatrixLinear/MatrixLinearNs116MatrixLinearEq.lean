import Proofs.ConvexMeasure.ConvexMeasureNs2030ContExpMem
import Proofs.ConvexMeasure.ConvexMeasureNs2030ConvexMeasureExists

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

theorem matrix_linear_eq_lem_4666 : IsCoreArithmeticEqPred898 := by
  intro sh matrix_eq_lem_2602 co rem ch cm n X _ U V J hU h
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  have h_supp_mem_hyp_54 : ∀ B, U.MatrixLinearNs220 B → V.MatrixLinearNs220 B := fun B ⟨r, W, hW, hB⟩ =>
    ⟨r, W, fun i => h.2.2.2.1 _ (hW i), fun x hx => hB x (convex_measure_subset_lem_22 h hx)⟩
  refine ⟨hV, h_supp_mem_hyp_54, fun φ hφ => Submodule.span_mono h_supp_mem_hyp_54 hφ, fun X' _ π d hπ => ?_⟩
  obtain ⟨hπ', -, -, hm⟩ := hc X' π d hπ
  have r := ConvexMeasureNs2030.matrix_linear_prop_lem_2044 sh co ch cm hU h hπ
  exact ⟨hπ', fun f hf => r.artin_galois_prop_lem_1672 hf, hm, r.sum_mem_lem_2074, fun φ hφ => ⟨fun f hf => r.convex_measure_exists_of_cont_lem_2 sh rem hφ hf,
    fun f hf => r.convex_measure_exists_of_cont_lem_6 sh rem hφ hf, r.convex_measure_eq_of_cont_lem_64 sh matrix_eq_lem_2602 rem hφ, r.convex_measure_eq_of_cont_lem_8 sh matrix_eq_lem_2602 rem hφ⟩⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
