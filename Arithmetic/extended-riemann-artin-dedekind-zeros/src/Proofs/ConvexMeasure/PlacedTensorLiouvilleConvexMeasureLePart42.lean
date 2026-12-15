module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensityCont16Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs166

theorem convex_measure_le_of_cont_lem_4 {F G : ConvexMeasureNs1422 Λ M → ConvexMeasureNs1422 Λ M → ℝ} (hF : Continuous fun p : ConvexMeasureNs1422 Λ M × ConvexMeasureNs1422 Λ M => F p.1 p.2)
    (hG : Continuous fun p : ConvexMeasureNs1422 Λ M × ConvexMeasureNs1422 Λ M => G p.1 p.2)
    (h : ∀ f (c c' : CoreArithmeticNs2430 M), F (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) ≤ G (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f)) (ξ η : ConvexMeasureNs1422 Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', hc, hc'⟩ := ConvexMeasureNs1422.log_eventually_lem_42 ξ η (half_pos hε) 0
  exact ⟨(c.convexMeasureDef_74 Λ f, c'.convexMeasureDef_74 Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

theorem convex_measure_le_of_cont_lem {F G : ConvexMeasureNs1422 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : CoreArithmeticNs2430 M), F (c.convexMeasureDef_74 Λ f) ≤ G (c.convexMeasureDef_74 Λ f)) (ξ : ConvexMeasureNs1422 Λ M) : F ξ ≤ G ξ :=
  convex_measure_le_of_cont_lem_4 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (z z' : M.F)

theorem convex_measure_eq_zero_lem_968 : ConvexMeasureNs1422.convex_measure_le_lem_46 s (0 : M.F) ξ = 0 := by
  have hc : ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ (0 : M.F) = 0 := convex_measure_iff_lem_82.1 (by rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 _ s, ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_iff_lem_362])
  have h0 (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1758.convex_measure_le_lem_46 s (0 : M.F) x = 0 := le_antisymm
    (by simpa [convex_measure_eq_zero_lem_128] using convex_measure_le_lem_3766 s 0 x)
    (by simpa [hc, convex_measure_eq_zero_lem_128] using convex_measure_le_lem_1808 s 0 x)
  simp [ConvexMeasureNs1422.convex_measure_le_lem_46, FilteredRingGrading.integralDef_30, h0]

theorem convex_measure_le_lem_782 : ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s z η ≤ norm_integral_eq_of_measurable_lem z * dist ξ η := by
  have clip (A : ℝ≥0) : ConvexMeasureNs1422.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) η ≤ norm_integral_eq_of_measurable_lem (z.convex_measure_le_lem_8 A) * dist ξ η := by
    refine convex_measure_le_of_cont_lem_4 (F := fun ξ η => ConvexMeasureNs1422.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) η)
      (G := fun ξ η => norm_integral_eq_of_measurable_lem (z.convex_measure_le_lem_8 A) * dist ξ η) ?_ (continuous_const.mul continuous_dist)
      (fun f c c' => ?_) ξ η
    · exact ((cont_eq_lem_136 s z A).comp continuous_fst).sub
        ((cont_eq_lem_136 s z A).comp continuous_snd)
    · have q := convex_measure_le_lem_2564 (Λ := Λ) c c' f s (z.convex_measure_le_lem_8 A) 0
      rwa [convex_measure_eq_zero_lem_968, convex_measure_eq_zero_lem_968, sub_zero, sub_zero] at q
  exact le_of_tendsto_of_tendsto' ((tendsto_eq_lem_314 ξ s z).sub (tendsto_eq_lem_314 η s z))
    (((FilteredRingGrading.tendsto_abs_integral_eq_lem z).dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem cont_integrable_eq_lem_2 : Continuous (ConvexMeasureNs1422.convex_measure_le_lem_46 s z : ConvexMeasureNs1422 Λ M → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (norm_integral_eq_of_measurable_lem z).toNNReal) fun ξ η => ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (convex_measure_eq_zero_lem_728 z)]
  exact ⟨convex_measure_le_lem_782 ξ η s z, dist_comm ξ η ▸ convex_measure_le_lem_782 η ξ s z⟩

theorem convex_measure_eq_of_cont_lem_56 : Continuous fun ξ : ConvexMeasureNs1422 Λ M => ξ.convex_measure_eq_lem_120 s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η => by simpa using ConvexMeasureNs1422.core_arithmetic_le_lem_2512 ξ η s).continuous

end ConvexMeasureNs166
end ConvexMeasureNs2026
end PlacedTensorLiouville
