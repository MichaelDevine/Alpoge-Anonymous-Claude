module

public import Proofs.ConvexMeasure.MatrixLinearNs370SumZmodExistsPart2

public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem

import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime]

theorem card_le_of_zmod_lem_24 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Ξ h_step_hyp_16826 : M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826)
    (C : Finset (OnePoint (ZMod p))) {x y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ C, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (y v)) (h : ∀ v ∈ C, MatrixLinearExpansionNs Ξ (x v) (y v)) (s) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p C y s) ∧
      (norm_integral_eq_of_measurable_lem (zmodDef_6 p C y s) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p C x s) → 3 ≤ C.card → s ∉ C →
        MatrixLinearExpansionNs Ξ (zmodDef_6 p C x s) (zmodDef_6 p C y s)) := by
  obtain ⟨N, d, _, hd, hcomm⟩ := sum_zmod_exists_lem_2 Ξ
  have hgx : zmodDef_6 p C (fun v => d.convexMeasureDef_370 (x v)) s = zmodDef_6 p C (fun v => d.convexMeasureDef_370 (y v)) s :=
    convex_measure_eq_lem_7684 (fun v core_arithmetic_eq_lem_15176 => dist_eq_zero.mp ((core_arithmetic_eq_lem_7428 hd _ _).symm.trans (h v core_arithmetic_eq_lem_15176))) s
  have hfy := hcomm C y s (sum_mem_lem_1044 h_step_hyp_60028 hy s).le
  have hny : norm_integral_eq_of_measurable_lem (zmodDef_6 p C (fun v => d.convexMeasureDef_370 (x v)) s) = norm_integral_eq_of_measurable_lem (zmodDef_6 p C y s) := by
    rw [hgx, ← hfy, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_6048]
  refine ⟨(convex_measure_le_lem_4202 p _ _ _ d _).trans hny.le, fun heq h3 hs => ?_⟩
  have hfx : d.convexMeasureDef_370 (zmodDef_6 p C x s) = zmodDef_6 p C (fun v => d.convexMeasureDef_370 (x v)) s :=
    convex_measure_eq_of_card_lem_2 p _ _ d (by rwa [Finset.card_map]) (by simpa using hs) (hny.le.trans heq)
  unfold MatrixLinearExpansionNs
  rw [core_arithmetic_eq_lem_7428 hd, hfx, hgx, ← hfy, dist_self]

end PlacedTensorLiouville.MatrixLinearNs370
