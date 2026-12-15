import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1338

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
open Hyperbolic (Space2 matrixNormSumDef derivDef_60)

def monoSumDef_2 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

lemma has_deriv_deriv_eq_lem_8 (x : ℝ) : HasDerivAt monoSumDef_2 (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_eq_lem_80 : deriv monoSumDef_2 = Real.smoothTransition :=
  funext fun x => (has_deriv_deriv_eq_lem_8 x).deriv

lemma deriv_eq_zero_lem_70 : ContDiff ℝ ∞ monoSumDef_2 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (has_deriv_deriv_eq_lem_8 x).differentiableAt, ?_⟩
  rw [deriv_eq_lem_80]
  exact Real.smoothTransition.contDiff

lemma convex_measure_eq_zero_lem_442 {x : ℝ} (hx : x ≤ 0) : monoSumDef_2 x = 0 := by
  unfold monoSumDef_2
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

lemma abs_le_lem_1000 (x : ℝ) : 0 ≤ monoSumDef_2 x := by
  rcases le_total x 0 with hx | hx
  · rw [convex_measure_eq_zero_lem_442 hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

lemma convex_measure_le_lem_1364 {x : ℝ} (hx : 1 ≤ x) : x - 1 ≤ monoSumDef_2 x := by
  unfold monoSumDef_2
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable 1 x)
    (fun s hs => (Real.smoothTransition.one_of_one_le hs.1).ge)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

lemma polynomial_rings_le_lem_14 : (2 : WithTop ℕ∞) ≤ ∞ := by simp

lemma cont_eq_lem_50 (n : ℕ) : ContDiff ℝ ∞ (fun y : Space2 n => matrixNormSumDef y) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

lemma polynomial_rings_le_lem_1180 {n : ℕ} (v : Space2 n) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end ConvexMeasureNs1338

theorem ConvexMeasureNs1338 : IsCoreArithmeticEqPred1532 := by
  intro matrix_linear_eq_lem_7804 n B Q hB hQ h_step_hyp_18422
  obtain ⟨h_step_hyp_1302, ρ, h_le_hyp_10892, h_le_hyp_9478, h_mem_hyp_3336⟩ := hB
  obtain ⟨-, -, hchain, h_step_hyp_41780⟩ := matrix_linear_eq_lem_7804.derivDef_60
  have h2 := ConvexMeasureNs1338.polynomial_rings_le_lem_14
  have hN := ConvexMeasureNs1338.cont_eq_lem_50 n
  have hrs := h_le_hyp_10892.add hN.contDiffOn
  have hrc : ContinuousOn (fun y => ρ y + Hyperbolic.matrixNormSumDef y) B := hrs.continuousOn
  obtain ⟨c, hc⟩ := hQ.bddAbove_image (hrc.mono h_step_hyp_18422)
  have h_eq_hyp_6320 : ∀ y ∈ Q, ρ y + Hyperbolic.matrixNormSumDef y ≤ c := fun y hy => hc (Set.mem_image_of_mem _ hy)
  set G : Set (Hyperbolic.Space2 n) := B ∩ (fun y => ρ y + Hyperbolic.matrixNormSumDef y) ⁻¹' Set.Iio (c + 2)
    with h_step_hyp_17858
  have hK := h_mem_hyp_3336 (c + 2)
  have h_step_hyp_46810 : {y ∈ B | ρ y ≤ c + 2} ⊆ B := fun y hy => hy.1
  have h_compact_hyp_18 : IsClosed ({y ∈ B | ρ y ≤ c + 2} ∩
      (fun y => ρ y + Hyperbolic.matrixNormSumDef y) ⁻¹' Set.Iic (c + 2)) :=
    (hrc.mono h_step_hyp_46810).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hK' := hK.of_isClosed_subset h_compact_hyp_18 Set.inter_subset_left
  have hGK : G ⊆ {y ∈ B | ρ y ≤ c + 2} ∩ (fun y => ρ y + Hyperbolic.matrixNormSumDef y) ⁻¹' Set.Iic (c + 2) := by
    intro y hy
    have h0 := ConvexMeasureNs1338.polynomial_rings_le_lem_1180 y
    have h1 : ρ y + Hyperbolic.matrixNormSumDef y < c + 2 := hy.2
    exact ⟨⟨hy.1, by linarith⟩, Set.mem_Iic.2 h1.le⟩
  have h_closed_mem_hyp_2 := closure_minimal hGK h_compact_hyp_18
  have h_le_hyp_790 : ∀ y ∈ B, ∀ v,
      Hyperbolic.derivDef_60 (fun z => ConvexMeasureNs1338.monoSumDef_2 (ρ z + Hyperbolic.matrixNormSumDef z - c)) y v =
      Real.smoothTransition (ρ y + Hyperbolic.matrixNormSumDef y - c) *
        (Hyperbolic.derivDef_60 ρ y v + Hyperbolic.matrixNormSumDef v) +
      deriv Real.smoothTransition (ρ y + Hyperbolic.matrixNormSumDef y - c) *
        ‖Hyperbolic.derivDef_8 (fun z => ((ρ z + Hyperbolic.matrixNormSumDef z - c : ℝ) : ℂ)) y v‖ ^ 2 := by
    intro y hy v
    have h_mem_hyp_240 : ContDiffAt ℝ 2 ρ y := (h_le_hyp_10892.contDiffAt (h_step_hyp_1302.mem_nhds hy)).of_le h2
    have h_log_hyp_246 : ContDiffAt ℝ 2 (fun z : Hyperbolic.Space2 n => Hyperbolic.matrixNormSumDef z) y :=
      hN.contDiffAt.of_le h2
    have h_step_hyp_59334 : ContDiffAt ℝ 2 (fun z => ρ z + Hyperbolic.matrixNormSumDef z) y := h_mem_hyp_240.add h_log_hyp_246
    have e1 := matrix_linear_eq_lem_7804.second.prop_fld_200 n (fun z => ρ z + Hyperbolic.matrixNormSumDef z) (fun _ => c) c y v h_step_hyp_59334
      contDiffAt_const
    have e2 := matrix_linear_eq_lem_7804.second.prop_fld_200 n ρ Hyperbolic.matrixNormSumDef c y v h_mem_hyp_240 h_log_hyp_246
    have matrix_linear_eq_lem_9940 : Hyperbolic.derivDef_60 (fun z => ρ z + Hyperbolic.matrixNormSumDef z - c) y v =
        Hyperbolic.derivDef_60 ρ y v + Hyperbolic.matrixNormSumDef v := by
      have := e1.2.1
      rw [e1.2.2.2.1, e2.1, (h_step_hyp_41780 n y v).1] at this
      calc Hyperbolic.derivDef_60 (fun z => ρ z + Hyperbolic.matrixNormSumDef z - c) y v = _ := this
        _ = _ := by ring
    have hfy : ContDiffAt ℝ 2 (fun z => ρ z + Hyperbolic.matrixNormSumDef z - c) y := h_step_hyp_59334.sub contDiffAt_const
    have matrix_linear_eq_lem_662 := hchain (Hyperbolic.Space2 n) ConvexMeasureNs1338.monoSumDef_2 (fun z => ρ z + Hyperbolic.matrixNormSumDef z - c) y v
      hfy (ConvexMeasureNs1338.deriv_eq_zero_lem_70.contDiffAt.of_le h2)
    rw [ConvexMeasureNs1338.deriv_eq_lem_80, matrix_linear_eq_lem_9940] at matrix_linear_eq_lem_662
    exact matrix_linear_eq_lem_662
  refine ⟨G, fun y => ConvexMeasureNs1338.monoSumDef_2 (ρ y + Hyperbolic.matrixNormSumDef y - c),
    hrc.isOpen_inter_preimage h_step_hyp_1302 isOpen_Iio, ?_, hK'.of_isClosed_subset isClosed_closure h_closed_mem_hyp_2,
    fun y hy => (h_closed_mem_hyp_2 hy).1.1, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨h_step_hyp_18422 hy, show ρ y + Hyperbolic.matrixNormSumDef y < c + 2 by linarith [h_eq_hyp_6320 y hy]⟩
  · exact ConvexMeasureNs1338.deriv_eq_zero_lem_70.comp_contDiffOn (hrs.sub contDiffOn_const)
  · intro y hy
    exact ConvexMeasureNs1338.convex_measure_eq_zero_lem_442 (by linarith [h_eq_hyp_6320 y hy])
  · intro y hy
    refine ⟨ConvexMeasureNs1338.abs_le_lem_1000 _, fun v => ?_⟩
    rw [h_le_hyp_790 y hy v]
    have h1 := Real.smoothTransition.nonneg (ρ y + Hyperbolic.matrixNormSumDef y - c)
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + Hyperbolic.matrixNormSumDef y - c)
    have h3 := h_le_hyp_9478 y hy v
    have h4 := ConvexMeasureNs1338.polynomial_rings_le_lem_1180 v
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg hd (sq_nonneg _))
  · intro y hy
    have hy2 : 2 ≤ ρ y + Hyperbolic.matrixNormSumDef y - c := by
      have h : ¬ (ρ y + Hyperbolic.matrixNormSumDef y < c + 2) := fun h => hy.2 ⟨hy.1, h⟩
      linarith [not_lt.1 h]
    have hr1 := ConvexMeasureNs1338.convex_measure_le_lem_1364 (by linarith : (1 : ℝ) ≤ ρ y + Hyperbolic.matrixNormSumDef y - c)
    refine ⟨by linarith, fun v => ?_⟩
    rw [h_le_hyp_790 y hy.1 v, Real.smoothTransition.one_of_one_le (by linarith)]
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + Hyperbolic.matrixNormSumDef y - c)
    have h3 := h_le_hyp_9478 y hy.1 v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _)))
    linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs144
