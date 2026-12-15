import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920
import Proofs.ConvexMeasure.ArtinGaloisNs896ComplexDerivSuppNorm

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem polynomial_rings_eq_lem_720 : IsConvexMeasureEqZeroPred2 → IsContIntegrableMeasurableLePred2 → IsConvexMeasureExistsPred84 := by
  intro hD hA
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨κ, h1, h2, h3, h4, h5⟩ := ArtinGaloisNs896.deriv_supp_norm_eq_zero_lem n
    exact ⟨κ, ⟨isCompact_closedBall _ _, h1, h2⟩, h3, h4, h5⟩
  intro n V _ _ _ G κ hκ
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have IsNormNormLePred : Continuous κ := hκ.test.2.1.continuous
  have linear_recurrence_eq_lem_476 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0 := hκ.test.2.2
  have ev : ∀ z, κ (-z) = κ z := fun z => by
    have h := hκ.IsAbsExistsPred256 (-1) z (by simp)
    rwa [neg_one_smul] at h
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisNs896.sum_eq_lem_442 G.a G.b
  obtain ⟨ι, hι⟩ := ArtinGaloisNs896.cont_exists_lem_2 G.i
  obtain ⟨B, hB⟩ := ArtinGaloisNs896.convex_measure_eq_lem_7126 G.q
  have hd : ∀ (f : E n → V) (y : E n), G.IsConvexMeasureEqPred148 f y = Φ (fderiv ℝ f y) := fun f y => (hΦ (fderiv ℝ f y)).symm
  refine ⟨‖ι‖, fun ε hε K f hf => ?_⟩
  have hh : ∀ g : E n → V, Continuous g →
      G.hom κ ε g = fun y => ∫ p, (κ p.1 • -ι p.1) (g (y - p.2 • p.1)) ∂ArtinGaloisNs896.nu_2 n ε := by
    intro g hg
    funext y
    rw [← ArtinGaloisNs896.integral_eq_of_cont_lem_12 IsNormNormLePred linear_recurrence_eq_lem_476 hε.le ι hg y]
    simp only [ConvexMeasureNs1070.hom, hι]
  have hfc : Continuous f := hf.2.1.continuous
  have m1 : Measurable fun z : E n => ε • z := (continuous_const_smul ε).measurable
  have log_sum_prod_exists_lem : Measurable fun p : E n × ℝ => p.2 • p.1 := (continuous_snd.smul continuous_fst).measurable
  have A1 := hA n V V (E n) volume (fun z => ε • z) K f m1 hf
  have A2 := hA n V V (E n × ℝ) (ArtinGaloisNs896.nu_2 n ε) (fun p => p.2 • p.1) K f log_sum_prod_exists_lem hf
  have ci : Continuous fun p : E n × ℝ => -ι p.1 := (ι.continuous.comp continuous_fst).neg
  obtain ⟨t1, d1⟩ := A1.2 (fun z => κ z • ContinuousLinearMap.id ℝ V) ε
    (ArtinGaloisNs896.integrable_eq_of_cont_lem_12 IsNormNormLePred linear_recurrence_eq_lem_476 (g := fun _ => ContinuousLinearMap.id ℝ V) continuous_const)
    (Eventually.of_forall fun z h => ArtinGaloisNs896.norm_le_lem_302 linear_recurrence_eq_lem_476 hε.le le_rfl h)
  obtain ⟨t2, d2⟩ := A2.2 (fun p => κ p.1 • -ι p.1) ε (ArtinGaloisNs896.integrable_eq_of_cont_lem_4 IsNormNormLePred linear_recurrence_eq_lem_476 ε ci) (ArtinGaloisNs896.norm_ne_zero_lem_56 linear_recurrence_eq_lem_476 ε fun p => -ι p.1)
  have h_eq_hyp_3670 : ConvexMeasureNs42 (cthickening ε K) (integralDef_4 κ ε f) := t1
  have h_deriv_hyp_4 : ∀ y X, fderiv ℝ (integralDef_4 κ ε f) y X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X := d1
  have mvpolyPolyIdealDef_142 : ConvexMeasureNs42 K (G.IsConvexMeasureEqPred148 f) := by
    refine ⟨hf.1, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
    · have h := hD n V G f y hf.2.1.contDiffAt
      exact h.1.add h.2.1
    · have h : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hf.1.isClosed.isOpen_compl.mem_nhds hy] with w hw using hf.2.2 w hw
      rw [hd, h.fderiv_eq]
      simp
  have matrix_linear_le_lem_378 : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X := by
    intro w X
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hD n V G f w hf.2.1.contDiffAt
    have h1 : (fun z => G.i X (f z)) = ι X ∘ f := funext fun z => (hι X (f z)).symm
    have h2 := ((ι X).hasFDerivAt.comp w (hf.2.1.differentiable (by simp) w).hasFDerivAt).fderiv
    have h3 := h X
    rw [hd, hd, h1, h2, ← hι] at h3
    exact h3
  refine ⟨h_eq_hyp_3670, by rw [hh f hfc]; exact t2, ?_, ?_, mvpolyPolyIdealDef_142, ?_, ?_, fun K' f' c hf' => ⟨?_, ?_, ?_⟩⟩
  · have integrable_deriv_eq_of_cont_lem : Integrable κ := IsNormNormLePred.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 1) linear_recurrence_eq_lem_476)
    have h := A1.1 κ (integralDef_4 κ ε f) integrable_deriv_eq_of_cont_lem hκ.nonneg h_eq_hyp_3670.2.1.continuous
      fun y => ArtinGaloisNs896.cont_norm_integral_eq_zero_lem hκ.nonneg fun z => f (y - ε • z)
    rwa [hκ.mass, one_mul] at h
  · have h := A2.1 (fun p => κ p.1 • ‖ι‖) _ (ArtinGaloisNs896.integrable_eq_of_cont_lem_4 IsNormNormLePred linear_recurrence_eq_lem_476 ε (g := fun _ => ‖ι‖) continuous_const)
      (fun p => mul_nonneg (hκ.nonneg p.1) (norm_nonneg ι)) t2.2.1.continuous
      fun y => ArtinGaloisNs896.submodule_le_lem_270 IsNormNormLePred linear_recurrence_eq_lem_476 hκ.nonneg ε ι hfc y
    rw [ArtinGaloisNs896.integral_eq_of_cont_lem IsNormNormLePred linear_recurrence_eq_lem_476 hκ.mass hε.le] at h
    rw [hh f hfc]
    exact h
  · funext y
    rw [hd, ArtinGaloisNs896.witt_subspace_prop_lem_6 IsNormNormLePred linear_recurrence_eq_lem_476 ε Φ hf.2.1 y (h_deriv_hyp_4 y)]
    simp only [integralDef_4, hd]
  · funext y
    rw [hh f hfc, hh _ mvpolyPolyIdealDef_142.2.1.continuous, Pi.add_apply, Pi.sub_apply]
    simp only [hd]
    exact ArtinGaloisNs896.integral_prop_of_cont_deriv_lem IsNormNormLePred linear_recurrence_eq_lem_476 hκ.mass hε.le ι Φ hf.2.1 matrix_linear_le_lem_378 y (d2 y)
  · have h_cont_hyp_54 : Continuous f' := hf'.2.1.continuous
    funext y
    have core_arithmetic_le_lem_4728 := ArtinGaloisNs896.integrable_eq_of_cont_lem_12 IsNormNormLePred linear_recurrence_eq_lem_476 (g := fun z => c • f (y - ε • z)) (by fun_prop)
    have core_arithmetic_le_lem_2850 := ArtinGaloisNs896.integrable_eq_of_cont_lem_12 IsNormNormLePred linear_recurrence_eq_lem_476 (g := fun z => f' (y - ε • z)) (by fun_prop)
    simp only [integralDef_4, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, ← integral_smul]
    simp only [smul_comm c (κ _)]
  · have h_cont_hyp_54 : Continuous f' := hf'.2.1.continuous
    have hc : Continuous (c • f) := hfc.const_smul c
    rw [hh _ (hc.add h_cont_hyp_54), hh f hfc, hh f' h_cont_hyp_54]
    funext y
    have core_arithmetic_le_lem_4728 := ArtinGaloisNs896.integrable_eq_of_cont_lem_6 IsNormNormLePred linear_recurrence_eq_lem_476 ε ι hc y
    have core_arithmetic_le_lem_2850 := ArtinGaloisNs896.integrable_eq_of_cont_lem_6 IsNormNormLePred linear_recurrence_eq_lem_476 ε ι h_cont_hyp_54 y
    have e : ∀ (p : E n × ℝ) (v : V), (κ p.1 • -ι p.1) (c • v) = c • (κ p.1 • -ι p.1) v := by
      intro p v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hι, map_smul, smul_neg,
        smul_comm c (κ _)]
    simp only [Pi.add_apply, map_add]
    rw [integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850]
    simp only [Pi.smul_apply, e, integral_smul]
  · simp only [integralDef_4, ← hB]
    exact ArtinGaloisNs896.integral_eq_of_cont_compact_lem IsNormNormLePred linear_recurrence_eq_lem_476 ev ε B hf.1 hf'.1 hfc hf'.2.1.continuous hf.2.2 hf'.2.2

end ProjectiveVarieties.CoreArithmeticNs3214
