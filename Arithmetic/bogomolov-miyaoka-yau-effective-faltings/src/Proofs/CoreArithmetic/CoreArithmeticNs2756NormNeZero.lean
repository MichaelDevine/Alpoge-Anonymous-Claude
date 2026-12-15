import Proofs.CoreArithmetic.CoreArithmeticNs588AbelianHeights36
import Proofs.CoreArithmetic.CoreArithmeticNs1240CoeffNormNe
import Proofs.ComplexAnalytic.ComplexAnalyticNs110ComplexAnalyticEq

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.ConvexMeasureNs1032.CoreArithmeticNs1096.CoreArithmeticNs2756

open Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CoreArithmeticNs2700 CoreArithmeticNs588

theorem norm_ne_zero_lem_46 {y : ℂ⸨X⸩} (hy : y ∈ coreArithmeticDef_76) (hy0 : y ≠ 0) :
    ∃ ε > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → abelianHeightsDef_36 y s ≠ 0 := by
  have hk : ∀ n < y.order, y.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hT := CoreArithmeticNs1240.tendsto_coeff_ne_of_norm_lem hy y.order hk
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hT.eventually_ne
    (HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨ε, hε, coeff_ne_zero_of_val_lem⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨ε, hε, fun s hs h_norm_lt_hyp_12 h => ?_⟩
  have := coeff_ne_zero_of_val_lem (by rwa [dist_zero_right]) hs
  exact this (by rw [show (∑' n : ℤ, y.coeff n * s ^ n) = abelianHeightsDef_36 y s from rfl, h, zero_mul])

theorem core_arithmetic_eq_zero_of_norm_lem_2 {y : ℂ⸨X⸩} (hy : y ∈ coreArithmeticDef_76) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → abelianHeightsDef_36 y s = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨δ, hδ, coeff_ne_zero_of_val_lem⟩ := norm_ne_zero_lem_46 hy hy0
  set t : ℝ := min ε δ / 2 with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have h_eq_hyp_2690 : t < ε := by have := min_le_left ε δ; linarith
  have h_norm_lt_hyp_96 : t < δ := by have := min_le_right ε δ; linarith
  have primeSpectrumIdealPrimeDef : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg matrix_linear_exists_lem_1318.le]
  have hs0 : (t : ℂ) ≠ 0 := by exact_mod_cast matrix_linear_exists_lem_1318.ne'
  exact coeff_ne_zero_of_val_lem t hs0 (by rw [primeSpectrumIdealPrimeDef]; exact h_norm_lt_hyp_96) (h t hs0 (by rw [primeSpectrumIdealPrimeDef]; exact h_eq_hyp_2690))

theorem diff_on_diff_prop_lem_2 {y : ℂ⸨X⸩} (hy : y ∈ coreArithmeticDef_76) :
    DifferentiableOn ℂ (abelianHeightsDef_36 y) (ball 0 1 \ {0}) := fun _ hs =>
  (CoreArithmeticNs1240.has_deriv_deriv_eq_of_norm_lem hy hs.2
    (mem_ball_zero_iff.mp hs.1)).differentiableAt.differentiableWithinAt

theorem abs_eq_zero_lem_194 {y : ℂ⸨X⸩} (hy : y ∈ coreArithmeticDef_76) (hy0 : y ≠ 0) :
    {s ∈ ball (0 : ℂ) 1 \ {0} | abelianHeightsDef_36 y s = 0}.Countable := by
  have hiso := ComplexAnalyticNs110.polynomial_rings_eventually_of_mvpoly_poly_lem_8 one_pos (diff_on_diff_prop_lem_2 hy)
    (norm_ne_zero_lem_46 hy hy0)
  have hc := ComplexAnalyticNs110.complex_analytic_prop_lem_78 (r := 1) (S := {t | abelianHeightsDef_36 y t = 0})
    fun s hs => hiso s hs
  refine hc.mono ?_
  intro s hs
  exact ⟨hs.1.1, hs.2⟩

theorem diff_on_diff_coeff_prop_lem {y : ℂ⸨X⸩} (hy : y ∈ coreArithmeticDef_76)
    (h0 : ∀ n < 0, y.coeff n = 0) :
    DifferentiableOn ℂ (Function.update (abelianHeightsDef_36 y) 0 (y.coeff 0)) (ball 0 1) := by
  have hT : Tendsto (abelianHeightsDef_36 y) (𝓝[≠] 0) (𝓝 (y.coeff 0)) := by
    have := CoreArithmeticNs1240.tendsto_coeff_ne_of_norm_lem hy 0 h0
    simp only [neg_zero, zpow_zero, mul_one] at this
    exact this
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ ({0} : Set ℂ) := by
    intro s _
    by_cases hs : s = 0
    · exact ⟨1, one_pos, fun t _ primeSpectrumIdealPrimeDef => by rw [hs] at primeSpectrumIdealPrimeDef; exact primeSpectrumIdealPrimeDef⟩
    · refine ⟨‖s‖, norm_pos_iff.mpr hs, fun t ht _ h_step_hyp_18114 => ?_⟩
      rw [Set.mem_singleton_iff] at h_step_hyp_18114
      rw [h_step_hyp_18114, mem_ball, dist_zero_left] at ht
      exact lt_irrefl _ ht
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ {0}, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖abelianHeightsDef_36 y t‖ ≤ C := by
    rintro s ⟨-, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := hT.norm.eventually (gt_mem_nhds (lt_add_one ‖y.coeff 0‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at matrix_linear_eq_of_mvpoly_poly_lem_12
    obtain ⟨ε, hε, hle⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12
    exact ⟨ε, hε, ‖y.coeff 0‖ + 1, fun t ht primeSpectrumIdealPrimeDef => (hle ht primeSpectrumIdealPrimeDef).le⟩
  obtain ⟨g, hg, hgf⟩ := ComplexAnalyticNs110.diff_on_diff_mem_lem_6 hS
    (diff_on_diff_prop_lem_2 hy) hb
  have hg0 : g 0 = y.coeff 0 := by
    have hc : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      ((hg 0 (mem_ball_self one_pos)).continuousWithinAt.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : abelianHeightsDef_36 y =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
        with t ht h_step_hyp_18114
      exact (hgf t ⟨ht.2, h_step_hyp_18114⟩).symm
    exact tendsto_nhds_unique hc (hT.congr' heq)
  refine hg.congr fun s hs => ?_
  by_cases hs0 : s = 0
  · subst hs0
    rw [Function.update_self, hg0]
  · rw [Function.update_of_ne hs0]
    exact (hgf s ⟨hs, hs0⟩).symm

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.ConvexMeasureNs1032.CoreArithmeticNs1096.CoreArithmeticNs2756
