import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs1238
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_eq_lem_16050 : IsCoreArithmeticEqPred1356 := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_step_hyp_61964, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 g E hE => ?_⟩
  have IsConvexMeasureExistsPred82 : convexMeasureDef_90 g⁻¹ (convexMeasureDef_90 g Z) = Z := funext fun α => MatrixLinearNs370.ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g (Z α)
  have h_exp_le_hyp_114 : IsZmodZmodExistsPred4 ((P : ℕ) ^ n) Z (fun α => convex_measure_eq_lem_1760 g⁻¹ (E α)) p := by
    have := h_step_hyp_61964 _ (convexMeasureDef_90 g Z) E p hE (fun α => (hL α).convex_measure_eq_lem_1760 g) g⁻¹
    rwa [IsConvexMeasureExistsPred82] at this
  have h_step_hyp_336 : (fun α => convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ (E α))) = E := funext fun α => by
    simpa using MatrixLinearNs370.ConvexMeasureNs182.core_arithmetic_eq_lem_12090 g⁻¹ (E α)
  have key := hw P hP (fun α => convex_measure_eq_lem_1760 g⁻¹ (E α)) g h_exp_le_hyp_114.1
  rw [h_step_hyp_336] at key
  have h_step_hyp_26672 : A.primeDef_126 P (g • y) = g • A.primeDef_126 P y := MatrixLinearNs110.convex_measure_eq_lem_7158 P g y
  rw [← key, h_step_hyp_26672, dist_smul]
  exact hT P hP h_le_hyp_15198 _ h_exp_le_hyp_114

theorem core_arithmetic_eq_lem_15404 : IsCoreArithmeticEqPred42 := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP h_le_hyp_15198 E hE => h' P hP h_le_hyp_15198 g E hE⟩

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs1238
