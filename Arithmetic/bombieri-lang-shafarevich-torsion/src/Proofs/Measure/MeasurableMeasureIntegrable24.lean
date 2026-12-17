import Proofs.Measure.MeasurableMeasureIntegrable23
import Proofs.Measure.MeasurableMeasureIntegrableEqZero3

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_3437 : complexDerivSumDef → measurableMeasureIntegrableDef_2 → integralComplexDef_8 := by
  intro hD hA
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨κ, h1, h2, h3, h4, h5⟩ := aux_sym_3065.aux_sym_9169 n
    exact ⟨κ, ⟨isCompact_closedBall _ _, h1, h2⟩, h3, h4, h5⟩
  intro n V _ _ _ G κ hκ
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have aux_sym_5653 : Continuous κ := hκ.test.2.1.continuous
  have aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0 := hκ.test.2.2
  have ev : ∀ z, κ (-z) = κ z := fun z => by
    have h := hκ.aux_sym_7321 (-1) z (by simp)
    rwa [neg_one_smul] at h
  obtain ⟨Φ, hΦ⟩ := aux_sym_3065.complex_sum_exists_lem_4 G.a G.b
  obtain ⟨ι, hι⟩ := aux_sym_3065.complex_eq_lem_120 G.i
  obtain ⟨B, hB⟩ := aux_sym_3065.aux_decl_977 G.q
  have hd : ∀ (f : E n → V) (y : E n), G.aux_sym_6275 f y = Φ (fderiv ℝ f y) := fun f y => (hΦ (fderiv ℝ f y)).symm
  refine ⟨‖ι‖, fun ε hε K f hf => ?_⟩
  have hh : ∀ g : E n → V, Continuous g →
      G.hom κ ε g = fun y => ∫ p, (κ p.1 • -ι p.1) (g (y - p.2 • p.1)) ∂aux_sym_3065.aux_sym_344 n ε := by
    intro g hg
    funext y
    rw [← aux_sym_3065.aux_eq_lem_14902 aux_sym_5653 aux_sym_5270 hε.le ι hg y]
    simp only [AuxNs3443.hom, hι]
  have hfc : Continuous f := hf.2.1.continuous
  have m1 : Measurable fun z : E n => ε • z := (continuous_const_smul ε).measurable
  have aux_sym_1112 : Measurable fun p : E n × ℝ => p.2 • p.1 := (continuous_snd.smul continuous_fst).measurable
  have A1 := hA n V V (E n) volume (fun z => ε • z) K f m1 hf
  have A2 := hA n V V (E n × ℝ) (aux_sym_3065.aux_sym_344 n ε) (fun p => p.2 • p.1) K f aux_sym_1112 hf
  have ci : Continuous fun p : E n × ℝ => -ι p.1 := (ι.continuous.comp continuous_fst).neg
  obtain ⟨t1, d1⟩ := A1.2 (fun z => κ z • ContinuousLinearMap.id ℝ V) ε
    (aux_sym_3065.aux_sym_10468 aux_sym_5653 aux_sym_5270 (g := fun _ => ContinuousLinearMap.id ℝ V) continuous_const)
    (Eventually.of_forall fun z h => aux_sym_3065.aux_sym_2749 aux_sym_5270 hε.le le_rfl h)
  obtain ⟨t2, d2⟩ := A2.2 (fun p => κ p.1 • -ι p.1) ε (aux_sym_3065.integrable_of_complex_continuous_lem_5 aux_sym_5653 aux_sym_5270 ε ci) (aux_sym_3065.aux_sym_7395 aux_sym_5270 ε fun p => -ι p.1)
  have h_step_20771 : AuxNs147 (cthickening ε K) (integralNormDef_2 κ ε f) := t1
  have h_step_15848 : ∀ y X, fderiv ℝ (integralNormDef_2 κ ε f) y X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X := d1
  have aux_sym_7125 : AuxNs147 K (G.aux_sym_6275 f) := by
    refine ⟨hf.1, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
    · have h := hD n V G f y hf.2.1.contDiffAt
      exact h.1.add h.2.1
    · have h : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hf.1.isClosed.isOpen_compl.mem_nhds hy] with w hw using hf.2.2 w hw
      rw [hd, h.fderiv_eq]
      simp
  have aux_sym_1814 : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X := by
    intro w X
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hD n V G f w hf.2.1.contDiffAt
    have h1 : (fun z => G.i X (f z)) = ι X ∘ f := funext fun z => (hι X (f z)).symm
    have h2 := ((ι X).hasFDerivAt.comp w (hf.2.1.differentiable (by simp) w).hasFDerivAt).fderiv
    have h3 := h X
    rw [hd, hd, h1, h2, ← hι] at h3
    exact h3
  refine ⟨h_step_20771, by rw [hh f hfc]; exact t2, ?_, ?_, aux_sym_7125, ?_, ?_, fun K' f' c hf' => ⟨?_, ?_, ?_⟩⟩
  · have aux_sym_10199 : Integrable κ := aux_sym_5653.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 1) aux_sym_5270)
    have h := A1.1 κ (integralNormDef_2 κ ε f) aux_sym_10199 hκ.nonneg h_step_20771.2.1.continuous
      fun y => aux_sym_3065.integral_norm_le_of_complex_lem_10 hκ.nonneg fun z => f (y - ε • z)
    rwa [hκ.mass, one_mul] at h
  · have h := A2.1 (fun p => κ p.1 • ‖ι‖) _ (aux_sym_3065.integrable_of_complex_continuous_lem_5 aux_sym_5653 aux_sym_5270 ε (g := fun _ => ‖ι‖) continuous_const)
      (fun p => mul_nonneg (hκ.nonneg p.1) (norm_nonneg ι)) t2.2.1.continuous
      fun y => aux_sym_3065.aux_le_lem_10580 aux_sym_5653 aux_sym_5270 hκ.nonneg ε ι hfc y
    rw [aux_sym_3065.integral_eq_of_complex_continuous_lem aux_sym_5653 aux_sym_5270 hκ.mass hε.le] at h
    rw [hh f hfc]
    exact h
  · funext y
    rw [hd, aux_sym_3065.aux_sym_306 aux_sym_5653 aux_sym_5270 ε Φ hf.2.1 y (h_step_15848 y)]
    simp only [integralNormDef_2, hd]
  · funext y
    rw [hh f hfc, hh _ aux_sym_7125.2.1.continuous, Pi.add_apply, Pi.sub_apply]
    simp only [hd]
    exact aux_sym_3065.integral_deriv_of_complex_lem aux_sym_5653 aux_sym_5270 hκ.mass hε.le ι Φ hf.2.1 aux_sym_1814 y (d2 y)
  · have h_step_9615 : Continuous f' := hf'.2.1.continuous
    funext y
    have aux_sym_7635 := aux_sym_3065.aux_sym_10468 aux_sym_5653 aux_sym_5270 (g := fun z => c • f (y - ε • z)) (by fun_prop)
    have aux_sym_4725 := aux_sym_3065.aux_sym_10468 aux_sym_5653 aux_sym_5270 (g := fun z => f' (y - ε • z)) (by fun_prop)
    simp only [integralNormDef_2, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [integral_add aux_sym_7635 aux_sym_4725, ← integral_smul]
    simp only [smul_comm c (κ _)]
  · have h_step_9615 : Continuous f' := hf'.2.1.continuous
    have hc : Continuous (c • f) := hfc.const_smul c
    rw [hh _ (hc.add h_step_9615), hh f hfc, hh f' h_step_9615]
    funext y
    have aux_sym_7635 := aux_sym_3065.aux_sym_7906 aux_sym_5653 aux_sym_5270 ε ι hc y
    have aux_sym_4725 := aux_sym_3065.aux_sym_7906 aux_sym_5653 aux_sym_5270 ε ι h_step_9615 y
    have e : ∀ (p : E n × ℝ) (v : V), (κ p.1 • -ι p.1) (c • v) = c • (κ p.1 • -ι p.1) v := by
      intro p v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hι, map_smul, smul_neg,
        smul_comm c (κ _)]
    simp only [Pi.add_apply, map_add]
    rw [integral_add aux_sym_7635 aux_sym_4725]
    simp only [Pi.smul_apply, e, integral_smul]
  · simp only [integralNormDef_2, ← hB]
    exact aux_sym_3065.integral_eq_of_complex_continuous_lem_2 aux_sym_5653 aux_sym_5270 ev ε B hf.1 hf'.1 hfc hf'.2.1.continuous hf.2.2 hf'.2.2

end aux_sym_7646.aux_sym_8701
