import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Measure.MeasurableMeasureIntegrableEq12

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_9193 : complexDef_411 → measurableMeasureIntegrableDef_2 → integralComplexDef_8 → complexDerivEventuallyDef_5 → integralComplexDerivDef_5 := by
  intro hG hA hM hP n F _ _ _ y₀ R f hR hf hC hB
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  haveI : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  obtain ⟨m, ⟨G⟩⟩ := hG n
  obtain ⟨κ, hκ⟩ := hM.1 n
  obtain ⟨ρ, h1, h2, h3, h4⟩ := MeasurableMeasureNs86.aux_sym_226 hκ.test.2.1 hκ.test.2.2 hκ.aux_sym_7321 hκ.mass (ε := R / 4) (by positivity)
  obtain ⟨u, hd, hz, ht⟩ := MeasurableMeasureNs86.aux_sym_216 hR h1 h2 h3 h4 (fun j f y => aux_decl_11 j f y) (fun _ _ _ => rfl)
    (fun h m u hh hc hm h0 hu hb =>
      (hA n (Fin n → F) F ((Fin n → ℂ) × ℝ) (volume.prod (volume.restrict (Set.Icc 0 1))) (fun p => p.2 • p.1)
        (tsupport h) h (Continuous.measurable (by fun_prop))
        ⟨hc, hh, fun y hy => image_eq_zero_of_notMem_tsupport hy⟩).1 m u hm h0 hu hb) hf hC hB
  refine ⟨u, fun y hy => (((hP n (Fin m → ℂ) G).2.1 F u y (hd y)).2 (hz y hy)).differentiableWithinAt, ht, ?_⟩
  obtain ⟨C, hb⟩ := (isCompact_closedBall y₀ R).exists_bound_of_continuousOn hd.continuous.continuousOn
  exact ⟨C, fun y hy => hb y (ball_subset_closedBall hy)⟩

end aux_sym_7646.aux_sym_8701
