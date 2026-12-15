import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq
import Proofs.ConvexMeasure.LiftDataInj48
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs1174
open PlacedTensorLiouville Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_eq_lem_20306 : IsCoreArithmeticLePred224 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h_le_hyp_15198 E hE => (h P hP h_le_hyp_15198 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem core_arithmetic_eq_lem_17330 : IsCoreArithmeticEqPred2508 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  rw [PlacedTensorLiouville.MatrixLinearNs370.Lift.core_arithmetic_eq_zero_lem_838]
  exact (FilteredRingGrading.abs_le_lem_1176 (show PlacedTensorLiouville.mass_2 ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
      (h P hP h_le_hyp_15198 E hE)

theorem core_arithmetic_eq_lem_24012 (hV : IsConvexMeasureEqPred252) : IsCoreArithmeticEqPred1230 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, convex_measure_eq_lem_1842, _, _, _, _, _, convex_measure_eq_lem_7494,
      _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => h P hP h_le_hyp_15198 E ?_⟩
  have := convex_measure_eq_lem_1842 _ Z' Z E (p - π) π hE (convex_measure_eq_lem_7494 Z Z' π hoff)
  rwa [sub_add_cancel] at this

theorem core_arithmetic_eq_lem_17584 : IsCoreArithmeticLePred216 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  have h1 : dist (A.primeDef_126 P y') (A.primeDef_126 P y) ≤ dist y' y := by
    simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.primeDef_126 P y') (A.primeDef_126 P y) (w P E), h P hP h_le_hyp_15198 E hE]

theorem core_arithmetic_eq_lem_20866 : IsCoreArithmeticLePred282 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  linarith [dist_triangle (A.primeDef_126 P y) (w P E) (w' P E), h P hP h_le_hyp_15198 E hE, hw P hP E hE.1]

theorem core_arithmetic_eq_lem_9138 : IsCoreArithmeticEqPred252 := fun _ _ => core_arithmetic_eq_lem_20306
theorem core_arithmetic_eq_lem_6618 : IsCoreArithmeticEqPred824 := fun _ _ => core_arithmetic_eq_lem_17330
theorem core_arithmetic_eq_lem_798 : IsCoreArithmeticEqPred2958 := fun hV _ => core_arithmetic_eq_lem_24012 hV
theorem core_arithmetic_eq_lem_23348 : IsCoreArithmeticEqPred2156 := fun _ _ => core_arithmetic_eq_lem_17584
theorem core_arithmetic_eq_lem_22370 : IsCoreArithmeticEqPred2192 := fun _ _ => core_arithmetic_eq_lem_20866

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs1174
