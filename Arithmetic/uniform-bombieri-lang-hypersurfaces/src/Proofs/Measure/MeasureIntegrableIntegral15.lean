import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegrableIntegralEq32
import Proofs.Measure.MeasureIntegrableIntegral33
import Proofs.Measure.MeasureIntegrableIntegralLt4
import Proofs.Measure.MeasureMatrixComplex2

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
namespace aux_sym_5167.AuxNs5459

private theorem continuous_of_complex_lem_42 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => aux_sym_310 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold aux_sym_310
  fun_prop

private theorem continuous_of_complex_lem_29 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => aux_sym_1609 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold aux_sym_1609
  fun_prop

private theorem continuous_lem_24 {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => aux_sym_3547 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.fderiv.continuousOn
  unfold aux_sym_3547
  fun_prop

private theorem complex_dist_lem_10 {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    AnalyticOnNhd ℝ (fun t => (f t : ℂ)) (closedBall 0 1) := fun z hz =>
  Complex.ofRealCLM.analyticAt _ |>.comp (hf z hz)

private theorem integrable_dist_of_complex_lem_2 {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem continuous_of_complex_lem_37 {N : ℕ} {X : ℂ → AuxStruct22 N} {s : Set ℂ} (hX : ContinuousOn X s) :
    ContinuousOn (fun z => aux_sym_1914 (X z)) s := by
  unfold aux_sym_1914
  have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
  fun_prop

private theorem aux_lt_lem_788 {N : ℕ} {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  unfold aux_sym_1914
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hi; positivity) (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private theorem continuous_of_complex_lem_44 {N : ℕ} {X V : ℂ → AuxStruct22 N} {s : Set ℂ} (hX : ContinuousOn X s)
    (hV : ContinuousOn V s) (h_step_54353 : ∀ z ∈ s, X z ≠ 0) : ContinuousOn (fun z => aux_decl_566 (X z) (V z)) s := by
  have h1 := continuous_of_complex_lem_37 hX
  have h2 := continuous_of_complex_lem_37 hV
  have h3 : ContinuousOn (fun z => star (X z) ⬝ᵥ V z) s := by
    unfold dotProduct
    have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
    have : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
    simp only [Pi.star_apply]
    fun_prop
  unfold aux_decl_566
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : 0 < aux_sym_1914 (X z) := by
    unfold aux_sym_1914
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h_step_54353 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  positivity

theorem aux_lem_30986 : AuxNs2367 := by
  intro hL hG hR h_step_8232 N T
  obtain ⟨C, hC⟩ := AuxNs2367.MeasureIntegrableNs24.integral_complex_le_lem_6 N T
  refine ⟨4 * C, ?_⟩
  intro X V A h_step_42629 h_step_13759 h_step_1663 hS
  have hX := h_step_42629.1
  have hV := h_step_13759.1
  have h_step_54353 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := by
    intro z hz h0
    have := h_step_1663 z hz
    simp [h0] at this
    linarith
  set P : ℂ → ℂ := fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t) with h_step_45036
  obtain ⟨h_step_43596, h_step_5792, h_step_40184⟩ := AuxNs2367.MeasureIntegrableNs24.dist_log_of_complex_lem hX hV h_step_54353
  obtain ⟨a, b, ha, hb, hab⟩ := h_step_8232 P (fun z hz => h_step_43596 z (sphere_subset_closedBall hz))
  have hPc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z := fun z hz => (h_step_43596 z hz).contDiffAt
  have hB := AuxNs2367.MeasureIntegrableNs35.integral_complex_le_lem_5 hG P a b hPc ha hb hab
  obtain ⟨aux_sym_9197, aux_sym_2752⟩ := hC X V h_step_42629 h_step_13759 h_step_1663
  have ha' : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  have h_step_2747 := continuous_of_complex_lem_42 h_step_43596
  have h_step_2151 := continuous_of_complex_lem_29 h_step_43596
  have aux_sym_7635 : IntegrableOn (fun z => ‖aux_sym_310 P z 1 - deriv a z‖ ^ 2) (ball (0 : ℂ) 1) :=
    integrable_dist_of_complex_lem_2 (by fun_prop)
  have aux_sym_5959 : IntegrableOn (fun z => ‖aux_sym_1609 P z 1‖ ^ 2) (ball (0 : ℂ) 1) := integrable_dist_of_complex_lem_2 (by fun_prop)
  refine ⟨a, ha, ?_, ?_⟩
  · calc ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2
        ≤ ∫ z in ball (0 : ℂ) 1, (2 * ‖aux_sym_310 P z 1‖ ^ 2 + 2 * ‖aux_sym_310 P z 1 - deriv a z‖ ^ 2) := by
          refine setIntegral_mono_on (integrable_dist_of_complex_lem_2 (by fun_prop)) (integrable_dist_of_complex_lem_2 (by fun_prop)) measurableSet_ball
            fun z _ => ?_
          have h := norm_sub_le (aux_sym_310 P z 1) (aux_sym_310 P z 1 - deriv a z)
          simp only [sub_sub_cancel] at h
          nlinarith [norm_nonneg (deriv a z), norm_nonneg (aux_sym_310 P z 1),
            norm_nonneg (aux_sym_310 P z 1 - deriv a z), sq_nonneg (‖aux_sym_310 P z 1‖ - ‖aux_sym_310 P z 1 - deriv a z‖)]
      _ = (2 * ∫ z in ball (0 : ℂ) 1, ‖aux_sym_310 P z 1‖ ^ 2) +
            2 * ∫ z in ball (0 : ℂ) 1, ‖aux_sym_310 P z 1 - deriv a z‖ ^ 2 := by
          rw [integral_add ((integrable_dist_of_complex_lem_2 (by fun_prop)).const_mul 2) (aux_sym_7635.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * C := by
          have e1 : ∫ z in ball (0 : ℂ) 1, ‖aux_sym_310 P z 1‖ ^ 2 ≤ C := aux_sym_9197
          have e2 : ∫ z in ball (0 : ℂ) 1, ‖aux_sym_1609 P z 1‖ ^ 2 ≤ C := aux_sym_2752
          linarith
  · set F : ℂ → ℝ := fun t => aux_decl_566 (X t) (V t) with h_step_29193
    set e : ℂ → ℝ := fun z => aux_decl_566 (X z) (deriv X z) with h_step_43349
    have h_step_18364 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
    have h_step_37113 : ContinuousOn (deriv X) (closedBall 0 1) := hX.deriv.continuousOn
    have ce : ContinuousOn e (closedBall 0 1) := continuous_of_complex_lem_44 h_step_18364 h_step_37113 h_step_54353
    have cF : ContinuousOn F (closedBall 0 1) := continuous_of_complex_lem_44 h_step_18364 hV.continuousOn h_step_54353
    have aux_sym_4725 : IntegrableOn (fun z => aux_sym_3547 F z 1) (ball (0 : ℂ) 1) := integrable_dist_of_complex_lem_2 (continuous_lem_24 h_step_5792)
    have aux_sym_10046 := continuous_of_complex_lem_42 (complex_dist_lem_10 h_step_5792)
    have aux_sym_4544 := continuous_of_complex_lem_29 (complex_dist_lem_10 h_step_40184)
    have aux_sym_6145 : IntegrableOn (fun z => 2 * (aux_sym_310 (fun t => (F t : ℂ)) z 1 *
        aux_sym_1609 (fun t => (Real.log (aux_sym_1914 (X t)) : ℂ)) z 1).re) (ball (0 : ℂ) 1) :=
      integrable_dist_of_complex_lem_2 (by fun_prop)
    have key : integralComplexDerivDef_10 X V a = ∫ z in ball (0 : ℂ) 1, (‖aux_sym_310 P z 1 - deriv a z‖ ^ 2 + aux_sym_3547 F z 1 +
        ‖aux_sym_1609 P z 1‖ ^ 2 + 2 * (aux_sym_310 (fun t => (F t : ℂ)) z 1 *
          aux_sym_1609 (fun t => (Real.log (aux_sym_1914 (X t)) : ℂ)) z 1).re) := by
      unfold integralComplexDerivDef_10
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact AuxNs2367.MeasureMatrixNs30.complex_deriv_of_analytic_lem X V a z (hX z hz') (hV z hz') (h_step_54353 z hz')
    have s1 := integral_add ((aux_sym_7635.add aux_sym_4725).add aux_sym_5959) aux_sym_6145
    have s2 := integral_add (aux_sym_7635.add aux_sym_4725) aux_sym_5959
    have aux_sym_7098 := integral_add aux_sym_7635 aux_sym_4725
    simp only [Pi.add_apply] at s1 s2
    rw [key, s1, s2, aux_sym_7098]
    have h3 : ∫ z in ball (0 : ℂ) 1, ‖aux_sym_1609 P z 1‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, F z * e z := by
      refine setIntegral_mono_on aux_sym_5959 (integrable_dist_of_complex_lem_2 (cF.mul ce)) measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact (AuxNs2367.MeasureMatrixNs30.deriv_norm_le_of_complex_lem_3 X V z (hX z hz') (hV z hz') (h_step_54353 z hz')).trans_eq (mul_comm _ _)
    have h4 : ∫ z in ball (0 : ℂ) 1, 2 * (aux_sym_310 (fun t => (F t : ℂ)) z 1 *
        aux_sym_1609 (fun t => (Real.log (aux_sym_1914 (X t)) : ℂ)) z 1).re ≤
        2 * A * (∫ z in ball (0 : ℂ) 1, e z) - 2 * ∫ z in ball (0 : ℂ) 1, F z * e z :=
      AuxNs2367.MeasureIntegrableNs20.integral_complex_le_lem_12 hL hG hR X V A hX hV h_step_54353 hS
    have h_step_14645 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hA : 0 ≤ A := le_trans (((hR N 0).2 (X 1) (h_step_54353 1 (sphere_subset_closedBall h_step_14645))).2 (V 1)).2.1
      (hS 1 h_step_14645).2
    have hE : ∫ z in ball (0 : ℂ) 1, e z ≤ aux_sym_1195 X := by
      refine setIntegral_mono_on (integrable_dist_of_complex_lem_2 ce) (integrable_dist_of_complex_lem_2 (ContinuousOn.div (continuous_of_complex_lem_37 h_step_37113) (continuous_of_complex_lem_37 h_step_18364)
        fun z hz => (aux_lt_lem_788 (h_step_54353 z hz)).ne')) measurableSet_ball fun z hz => ?_
      exact (((hR N 0).2 (X z) (h_step_54353 z (ball_subset_closedBall hz))).2 (deriv X z)).2.2.1
    have h_step_6701 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * A)
    linarith

end aux_sym_5167.AuxNs5459
