module

public import Proofs.ConvexMeasure.MatrixLinearNs370SumZmodExists
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ZmodMem30
import Proofs.ConvexMeasure.MatrixLinearNs370CurveReduction

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime]

theorem card_le_of_zmod_lem_24 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Ξ h_step_hyp_16826 : M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (y v)) (h : ∀ v ∈ C, MatrixLinearExpansionNs Ξ (x v) (y v)) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p C y s) ∧
      (norm_integral_eq_of_measurable_lem (zmodDef_6 p C y s) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) → 3 ≤ C.card → s ∉ C → MatrixLinearExpansionNs Ξ (zmodDef_6 p C x s) (zmodDef_6 p C y s)) := by
  obtain ⟨N, d, V', matrixLinearDef_1292, bot⟩ := sum_zmod_exists_lem_2 Ξ
  have statement_type_bridge : zmodDef_6 p C (fun v => d.convexMeasureDef_370 (x v)) s = d.convexMeasureDef_370 (zmodDef_6 p C y s) := by
    rw [bot C y s (sum_mem_lem_1044 h_step_hyp_60028 hy s).le]
    exact convex_measure_eq_lem_7684 (fun v core_arithmetic_eq_lem_15176 => dist_eq_zero.1 ((core_arithmetic_eq_lem_7428 matrixLinearDef_1292 _ _).symm.trans (h v core_arithmetic_eq_lem_15176))) s
  have convex_measure_eq_lem_6682 : norm_integral_eq_of_measurable_lem (zmodDef_6 p C (fun v => d.convexMeasureDef_370 (x v)) s) = norm_integral_eq_of_measurable_lem (zmodDef_6 p C y s) := by
    rw [statement_type_bridge]
    exact (FilteredRingGrading.convex_measure_le_lem_168 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) (zmodDef_6 p C y s) 0).2
  let x' : OnePoint (AlgClosureLoc6 p) → M.F := fun v => x (Function.invFun (linear_recurrence_le_lem p) v)
  refine ⟨(convex_measure_le_lem_4202 p (C.map (linear_recurrence_le_lem p)) x' (linear_recurrence_le_lem p s) d (linear_recurrence_le_lem p s)).trans convex_measure_eq_lem_6682.le, fun le h3 hs => ?_⟩
  rw [MatrixLinearExpansionNs, core_arithmetic_eq_lem_7428 matrixLinearDef_1292, ← statement_type_bridge, dist_eq_zero]
  exact convex_measure_eq_of_card_lem_2 p (C.map (linear_recurrence_le_lem p)) x' d (s := linear_recurrence_le_lem p s) (by simpa using h3) (by simpa using hs) (convex_measure_eq_lem_6682.trans_le le)

end PlacedTensorLiouville.MatrixLinearNs370
