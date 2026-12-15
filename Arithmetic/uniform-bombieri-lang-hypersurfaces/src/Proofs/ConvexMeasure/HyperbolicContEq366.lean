import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1486DerivDerivEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1264ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1124TensorLiouvilleLt
import Proofs.TensorLiouville.TensorLiouvilleNs126Cont62

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
namespace Arithmetic2.Hyperbolic

private theorem cont_eq_lem_366 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => derivDef_8 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold derivDef_8
  fun_prop

private theorem cont_eq_lem_236 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => derivDef_32 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold derivDef_32
  fun_prop

private theorem cont_eq_of_analytic_lem {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => derivDef_60 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.fderiv.continuousOn
  unfold derivDef_60
  fun_prop

private theorem analytic_eq_lem_56 {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    AnalyticOnNhd ℝ (fun t => (f t : ℂ)) (closedBall 0 1) := fun z hz =>
  Complex.ofRealCLM.analyticAt _ |>.comp (hf z hz)

private theorem integrable_prop_of_cont_lem_8 {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem cont_eq_lem_308 {N : ℕ} {X : ℂ → Space2 N} {s : Set ℂ} (hX : ContinuousOn X s) :
    ContinuousOn (fun z => matrixNormSumDef (X z)) s := by
  unfold matrixNormSumDef
  have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
  fun_prop

private theorem tensor_liouville_lt_lem_26 {N : ℕ} {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  unfold matrixNormSumDef
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hi; positivity) (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private theorem cont_eq_lem_376 {N : ℕ} {X V : ℂ → Space2 N} {s : Set ℂ} (hX : ContinuousOn X s)
    (hV : ContinuousOn V s) (h_step_hyp_61424 : ∀ z ∈ s, X z ≠ 0) : ContinuousOn (fun z => matrixNormDef (X z) (V z)) s := by
  have h1 := cont_eq_lem_308 hX
  have h2 := cont_eq_lem_308 hV
  have h3 : ContinuousOn (fun z => star (X z) ⬝ᵥ V z) s := by
    unfold dotProduct
    have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
    have : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
    simp only [Pi.star_apply]
    fun_prop
  unfold matrixNormDef
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : 0 < matrixNormSumDef (X z) := by
    unfold matrixNormSumDef
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h_step_hyp_61424 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  positivity

theorem convex_measure_eq_lem_7156 : ConvexMeasureNs740 := by
  intro hL hG hR h_finrank_le_hyp_28 N T
  obtain ⟨C, hC⟩ := ConvexMeasureNs740.ConvexMeasureNs1264.norm_integral_exists_lem N T
  refine ⟨4 * C, ?_⟩
  intro X V A h_le_hyp_11880 h_step_hyp_15584 h_le_hyp_470 hS
  have hX := h_le_hyp_11880.1
  have hV := h_step_hyp_15584.1
  have h_step_hyp_61424 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := by
    intro z hz h0
    have := h_le_hyp_470 z hz
    simp [h0] at this
    linarith
  set P : ℂ → ℂ := fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t) with h_step_hyp_50862
  obtain ⟨h_step_hyp_49270, h_mem_hyp_488, h_step_hyp_45518⟩ := ConvexMeasureNs740.ConvexMeasureNs1264.analytic_log_eq_lem hX hV h_step_hyp_61424
  obtain ⟨a, b, ha, hb, hab⟩ := h_finrank_le_hyp_28 P (fun z hz => h_step_hyp_49270 z (sphere_subset_closedBall hz))
  have hPc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z := fun z hz => (h_step_hyp_49270 z hz).contDiffAt
  have hB := ConvexMeasureNs740.ConvexMeasureNs1486.deriv_norm_le_of_analytic_lem hG P a b hPc ha hb hab
  obtain ⟨val_fld_5610, val_fld_1540⟩ := hC X V h_le_hyp_11880 h_step_hyp_15584 h_le_hyp_470
  have ha' : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  have h_eq_hyp_424 := cont_eq_lem_366 h_step_hyp_49270
  have h_eq_hyp_342 := cont_eq_lem_236 h_step_hyp_49270
  have core_arithmetic_le_lem_4728 : IntegrableOn (fun z => ‖derivDef_8 P z 1 - deriv a z‖ ^ 2) (ball (0 : ℂ) 1) :=
    integrable_prop_of_cont_lem_8 (by fun_prop)
  have core_arithmetic_le_lem_3670 : IntegrableOn (fun z => ‖derivDef_32 P z 1‖ ^ 2) (ball (0 : ℂ) 1) := integrable_prop_of_cont_lem_8 (by fun_prop)
  refine ⟨a, ha, ?_, ?_⟩
  · calc ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2
        ≤ ∫ z in ball (0 : ℂ) 1, (2 * ‖derivDef_8 P z 1‖ ^ 2 + 2 * ‖derivDef_8 P z 1 - deriv a z‖ ^ 2) := by
          refine setIntegral_mono_on (integrable_prop_of_cont_lem_8 (by fun_prop)) (integrable_prop_of_cont_lem_8 (by fun_prop)) measurableSet_ball
            fun z _ => ?_
          have h := norm_sub_le (derivDef_8 P z 1) (derivDef_8 P z 1 - deriv a z)
          simp only [sub_sub_cancel] at h
          nlinarith [norm_nonneg (deriv a z), norm_nonneg (derivDef_8 P z 1),
            norm_nonneg (derivDef_8 P z 1 - deriv a z), sq_nonneg (‖derivDef_8 P z 1‖ - ‖derivDef_8 P z 1 - deriv a z‖)]
      _ = (2 * ∫ z in ball (0 : ℂ) 1, ‖derivDef_8 P z 1‖ ^ 2) +
            2 * ∫ z in ball (0 : ℂ) 1, ‖derivDef_8 P z 1 - deriv a z‖ ^ 2 := by
          rw [integral_add ((integrable_prop_of_cont_lem_8 (by fun_prop)).const_mul 2) (core_arithmetic_le_lem_4728.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * C := by
          have e1 : ∫ z in ball (0 : ℂ) 1, ‖derivDef_8 P z 1‖ ^ 2 ≤ C := val_fld_5610
          have e2 : ∫ z in ball (0 : ℂ) 1, ‖derivDef_32 P z 1‖ ^ 2 ≤ C := val_fld_1540
          linarith
  · set F : ℂ → ℝ := fun t => matrixNormDef (X t) (V t) with h_step_hyp_33128
    set e : ℂ → ℝ := fun z => matrixNormDef (X z) (deriv X z) with h_step_hyp_48986
    have h_card_eq_hyp_30 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
    have h_cont_hyp_172 : ContinuousOn (deriv X) (closedBall 0 1) := hX.deriv.continuousOn
    have ce : ContinuousOn e (closedBall 0 1) := cont_eq_lem_376 h_card_eq_hyp_30 h_cont_hyp_172 h_step_hyp_61424
    have cF : ContinuousOn F (closedBall 0 1) := cont_eq_lem_376 h_card_eq_hyp_30 hV.continuousOn h_step_hyp_61424
    have core_arithmetic_le_lem_2850 : IntegrableOn (fun z => derivDef_60 F z 1) (ball (0 : ℂ) 1) := integrable_prop_of_cont_lem_8 (cont_eq_of_analytic_lem h_mem_hyp_488)
    have combinatoricsGraphDef_634 := cont_eq_lem_366 (analytic_eq_lem_56 h_mem_hyp_488)
    have combinatoricsGraphDef_290 := cont_eq_lem_236 (analytic_eq_lem_56 h_step_hyp_45518)
    have core_arithmetic_le_lem_3792 : IntegrableOn (fun z => 2 * (derivDef_8 (fun t => (F t : ℂ)) z 1 *
        derivDef_32 (fun t => (Real.log (matrixNormSumDef (X t)) : ℂ)) z 1).re) (ball (0 : ℂ) 1) :=
      integrable_prop_of_cont_lem_8 (by fun_prop)
    have key : derivIntegralDef_2 X V a = ∫ z in ball (0 : ℂ) 1, (‖derivDef_8 P z 1 - deriv a z‖ ^ 2 + derivDef_60 F z 1 +
        ‖derivDef_32 P z 1‖ ^ 2 + 2 * (derivDef_8 (fun t => (F t : ℂ)) z 1 *
          derivDef_32 (fun t => (Real.log (matrixNormSumDef (X t)) : ℂ)) z 1).re) := by
      unfold derivIntegralDef_2
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact ConvexMeasureNs740.TensorLiouvilleNs126.deriv_norm_eq_lem X V a z (hX z hz') (hV z hz') (h_step_hyp_61424 z hz')
    have s1 := integral_add ((core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850).add core_arithmetic_le_lem_3670) core_arithmetic_le_lem_3792
    have s2 := integral_add (core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850) core_arithmetic_le_lem_3670
    have witt_subspace_eq_lem_2272 := integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
    simp only [Pi.add_apply] at s1 s2
    rw [key, s1, s2, witt_subspace_eq_lem_2272]
    have h3 : ∫ z in ball (0 : ℂ) 1, ‖derivDef_32 P z 1‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, F z * e z := by
      refine setIntegral_mono_on core_arithmetic_le_lem_3670 (integrable_prop_of_cont_lem_8 (cF.mul ce)) measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact (ConvexMeasureNs740.TensorLiouvilleNs126.deriv_norm_le_lem_4 X V z (hX z hz') (hV z hz') (h_step_hyp_61424 z hz')).trans_eq (mul_comm _ _)
    have h4 : ∫ z in ball (0 : ℂ) 1, 2 * (derivDef_8 (fun t => (F t : ℂ)) z 1 *
        derivDef_32 (fun t => (Real.log (matrixNormSumDef (X t)) : ℂ)) z 1).re ≤
        2 * A * (∫ z in ball (0 : ℂ) 1, e z) - 2 * ∫ z in ball (0 : ℂ) 1, F z * e z :=
      ConvexMeasureNs740.ConvexMeasureNs1124.log_integral_le_of_analytic_lem hL hG hR X V A hX hV h_step_hyp_61424 hS
    have h_submodule_mem_hyp_24 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hA : 0 ≤ A := le_trans (((hR N 0).2 (X 1) (h_step_hyp_61424 1 (sphere_subset_closedBall h_submodule_mem_hyp_24))).2 (V 1)).2.1
      (hS 1 h_submodule_mem_hyp_24).2
    have hE : ∫ z in ball (0 : ℂ) 1, e z ≤ derivIntegralDef X := by
      refine setIntegral_mono_on (integrable_prop_of_cont_lem_8 ce) (integrable_prop_of_cont_lem_8 (ContinuousOn.div (cont_eq_lem_308 h_cont_hyp_172) (cont_eq_lem_308 h_card_eq_hyp_30)
        fun z hz => (tensor_liouville_lt_lem_26 (h_step_hyp_61424 z hz)).ne')) measurableSet_ball fun z hz => ?_
      exact (((hR N 0).2 (X z) (h_step_hyp_61424 z (ball_subset_closedBall hz))).2 (deriv X z)).2.2.1
    have h_step_hyp_7626 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * A)
    linarith

end Arithmetic2.Hyperbolic
