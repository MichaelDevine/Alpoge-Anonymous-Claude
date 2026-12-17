import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2591.MeasureIntegrableNs36

variable {n : ℕ}

private lemma aux_mem_lem_192 (θ : Fin n → ℝ) :
    (fun i => max 0 (min (θ i) (2 * Real.pi))) ∈ Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi) :=
  ⟨fun i => le_max_left _ _, fun i => max_le (by positivity) (min_le_right _ _)⟩

private def auxDef_11443 (θ : Fin n → ℝ) : Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi) :=
  ⟨_, aux_mem_lem_192 θ⟩

private lemma continuous_lem_44 : Continuous (auxDef_11443 (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.max ((continuous_apply i).min continuous_const)) _

private lemma aux_eq_lem_9580 {θ : Fin n → ℝ} (hθ : θ ∈ Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)) :
    (auxDef_11443 θ : Fin n → ℝ) = θ := by
  funext i
  simp [auxDef_11443, min_eq_left (hθ.2 i)]
  exact hθ.1 i

private lemma eq_of_complex_lem_432 {X : Type*} [TopologicalSpace X] {u : C(X, ℂ)} (hu : IsUnit u) (x : X) :
    Ring.inverse u x = (u x)⁻¹ := by
  have h := congrArg (fun v : C(X, ℂ) => v x) (Ring.inverse_mul_cancel u hu)
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply] at h
  exact eq_inv_of_mul_eq_one_left h

private def integrableIntegralLinearMapDef (G : (Fin n → ℝ) → ℂ) (hG : Continuous G) :
    C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), G θ * φ (auxDef_11443 θ)
      map_add' := fun φ ψ => by
        have hi : ∀ χ : C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ),
            IntegrableOn (fun θ => G θ * χ (auxDef_11443 θ)) (Icc 0 fun _ => 2 * Real.pi) := fun χ =>
          (hG.mul (χ.continuous.comp continuous_lem_44)).continuousOn.integrableOn_compact
            isCompact_Icc
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (hi φ) (hi ψ)
      map_smul' := fun c φ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
        exact integral_const_mul c _ }
    (∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ‖G θ‖) (fun φ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun θ => ?_)
      · exact ((hG.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _))

private def complexExpDef_25 (y : Fin n → ℂ) (R : ℝ) (j : Fin n) :
    C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ) :=
  ⟨fun θ => y j + R * exp ((θ : Fin n → ℝ) j * I), continuous_const.add (continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_subtype_val)).mul continuous_const)))⟩

private lemma of_complex_norm_lem_26 {y : Fin n → ℂ} {R : ℝ} {j : Fin n} {w : ℂ} (hw : ‖w - y j‖ < R) :
    IsUnit (complexExpDef_25 y R j - w • 1) := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero]
  intro θ h
  simp only [complexExpDef_25, ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one] at h
  have h' : w - y j = R * exp ((θ : Fin n → ℝ) j * I) := by linear_combination -h
  have hR : 0 ≤ R := (norm_nonneg _).trans hw.le
  rw [h', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hR] at hw
  exact lt_irrefl _ hw

private def complexProdDef_13 (y : Fin n → ℂ) (R : ℝ) (z : Fin n → ℂ) :
    C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ) :=
  ∏ j, Ring.inverse (complexExpDef_25 y R j - z j • 1)

private lemma exp_prod_eq_of_complex_lem_2 {y : Fin n → ℂ} {R : ℝ} {z : Fin n → ℂ} (hz : z ∈ ball y R)
    (θ : Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)) :
    complexProdDef_13 y R z θ = ∏ j, (y j + R * exp ((θ : Fin n → ℝ) j * I) - z j)⁻¹ := by
  rw [complexProdDef_13, ContinuousMap.prod_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hw : ‖z j - y j‖ < R := by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist z y j).trans_lt (mem_ball.1 hz)
  rw [eq_of_complex_lem_432 (of_complex_norm_lem_26 hw)]
  simp [complexExpDef_25]

private lemma complex_analytic_of_dist_lem_2 {y : Fin n → ℂ} {R : ℝ} {z : Fin n → ℂ} (hz : z ∈ ball y R) :
    AnalyticAt ℂ (complexProdDef_13 y R) z := by
  have : complexProdDef_13 y R = fun x => ∏ j ∈ Finset.univ, Ring.inverse (complexExpDef_25 y R j - x j • 1) := by
    funext x
    simp [complexProdDef_13]
  rw [this]
  refine Finset.analyticAt_fun_prod (𝕜 := ℂ) (A := C(Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), ℂ))
    (Finset.univ : Finset (Fin n)) fun j _ => ?_
  have hw : ‖z j - y j‖ < R := by
    rw [← dist_eq_norm]
    exact (dist_le_pi_dist z y j).trans_lt (mem_ball.1 hz)
  have hu := of_complex_norm_lem_26 hw
  have hinv : AnalyticAt ℂ Ring.inverse (complexExpDef_25 y R j - z j • 1) := by
    have := analyticAt_inverse (𝕜 := ℂ) hu.unit
    rwa [hu.unit_spec] at this
  have aux_sym_7472 : AnalyticAt ℂ (fun x : Fin n → ℂ => complexExpDef_25 y R j - x j • 1) z :=
    analyticAt_const.sub
      (((ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z).smul analyticAt_const)
  exact AnalyticAt.comp (g := Ring.inverse) (f := fun x : Fin n → ℂ => complexExpDef_25 y R j - x j • 1)
    hinv aux_sym_7472

private lemma dist_mem_of_complex_lem_3 {y : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : Fin n → ℝ) :
    torusMap y (fun _ => R) θ ∈ closedBall y R := by
  rw [mem_closedBall, dist_pi_le_iff hR]
  intro j
  simp [torusMap, dist_eq_norm, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hR]

theorem complex_dist_of_continuous_lem {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousOn f (closedBall y R))
    (hrep : ∀ z ∈ ball y R, f z = ((2 * Real.pi * I : ℂ) ^ n)⁻¹ *
      torusIntegral (fun ζ => (∏ j, (ζ j - z j)⁻¹) * f ζ) y (fun _ => R)) :
    AnalyticOnNhd ℂ f (ball y R) := by
  intro z₀ hz₀
  set G : (Fin n → ℝ) → ℂ := fun θ => ((2 * Real.pi * I : ℂ) ^ n)⁻¹ *
    ((∏ i, (R : ℂ) * exp (θ i * I) * I) * f (torusMap y (fun _ => R) θ)) with h_step_15761
  have hG : Continuous G := by
    have hf : Continuous fun θ => f (torusMap y (fun _ => R) θ) :=
      hc.comp_continuous (by unfold torusMap; fun_prop) (dist_mem_of_complex_lem_3 hR.le)
    have hp : Continuous fun θ : Fin n → ℝ => ∏ i, (R : ℂ) * exp (θ i * I) * I :=
      continuous_finsetProd _ fun i _ => by fun_prop
    exact continuous_const.mul (hp.mul hf)
  have h_step_17389 : AnalyticAt ℂ (fun z => integrableIntegralLinearMapDef G hG (complexProdDef_13 y R z)) z₀ :=
    (integrableIntegralLinearMapDef G hG).analyticAt _ |>.comp (complex_analytic_of_dist_lem_2 hz₀)
  refine h_step_17389.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
  rw [hrep z hz, torusIntegral, ← integral_const_mul]
  simp only [integrableIntegralLinearMapDef, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  rw [exp_prod_eq_of_complex_lem_2 hz, aux_eq_lem_9580 hθ, h_step_15761]
  simp only [smul_eq_mul, torusMap]
  ring

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2591.MeasureIntegrableNs36
