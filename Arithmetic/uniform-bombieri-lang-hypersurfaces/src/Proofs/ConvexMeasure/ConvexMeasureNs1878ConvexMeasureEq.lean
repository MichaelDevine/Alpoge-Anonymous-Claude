import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1878

variable {n : ℕ}

private lemma convex_measure_eq_of_supp_lem_2 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {u θ : Space2 n → 𝔸} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Ω) : ContDiff ℝ ∞ fun y => u y * θ y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact (hu.contDiffAt (h_step_hyp_61992.mem_nhds hy)).mul hθ.contDiffAt
  · have h0 : θ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hs h))
    have : (fun y => u y * θ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

private lemma complex_analytic_eq_lem_344 {f g : Space2 n → ℝ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (v : Space2 n) :
    derivDef_60 f y v = derivDef_60 g y v := by
  unfold derivDef_60
  rw [h.fderiv.fderiv_eq]

private lemma deriv_eq_lem_776 {f g : Space2 n → ℂ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (v : Space2 n) :
    derivDef_8 f y v = derivDef_8 g y v := by
  unfold derivDef_8
  rw [h.fderiv_eq]

private lemma convex_measure_eq_lem_4202 {f g : Space2 n → ℂ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (v : Space2 n) :
    derivDef_32 f y v = derivDef_32 g y v := by
  unfold derivDef_32
  rw [h.fderiv_eq]

private def diffDerivDef (u : Space2 n → ℝ) (y v : Space2 n) : ℂ :=
  ((fderiv ℝ u y v : ℂ) - I * (fderiv ℝ u y (I • v) : ℂ)) / 2

private lemma convex_measure_eq_of_diff_lem_28 {u : Space2 n → ℝ} {y : Space2 n} (hu : DifferentiableAt ℝ u y) (v : Space2 n) :
    derivDef_8 (fun z => (u z : ℂ)) y v = diffDerivDef u y v := by
  have : fderiv ℝ (fun z => (u z : ℂ)) y = ofRealCLM.comp (fderiv ℝ u y) :=
    (ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
  simp [derivDef_8, diffDerivDef, this]

private lemma convex_measure_eq_of_diff_lem {f g : Space2 n → ℂ} {y : Space2 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : Space2 n) :
    derivDef_8 (fun z => f z * g z) y v = derivDef_8 f y v * g y + f y * derivDef_8 g y v := by
  have : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := fderiv_mul hf hg
  simp only [derivDef_8, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma exp_eq_of_diff_lem {u : Space2 n → ℝ} {y : Space2 n} (hu : DifferentiableAt ℝ u y) (v : Space2 n) :
    derivDef_8 (fun z => (Real.exp (u z) : ℂ)) y v = Real.exp (u y) * diffDerivDef u y v := by
  rw [convex_measure_eq_of_diff_lem_28 (hu.exp) v]
  have : fderiv ℝ (fun z => Real.exp (u z)) y = Real.exp (u y) • fderiv ℝ u y := by
    simpa using (hu.hasFDerivAt.exp).fderiv
  simp only [diffDerivDef, this, ContinuousLinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma convex_measure_eq_of_diff_lem_2 {u w : Space2 n → ℝ} {y : Space2 n} (hu : DifferentiableAt ℝ u y)
    (hw : DifferentiableAt ℝ w y) (v : Space2 n) : diffDerivDef (fun z => u z - w z) y v = diffDerivDef u y v - diffDerivDef w y v := by
  have : fderiv ℝ (fun z => u z - w z) y = fderiv ℝ u y - fderiv ℝ w y := fderiv_sub hu hw
  simp only [diffDerivDef, this, ContinuousLinearMap.sub_apply, ofReal_sub]
  ring

private lemma convex_measure_prop_of_euclid_measurable_lem {f : Space2 n → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) < ⊤) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  have e : ∀ y, ‖‖f y‖ ^ 2‖ₑ = ENNReal.ofReal (‖f y‖ ^ 2) := fun y => Real.enorm_eq_ofReal (by positivity)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_prop_of_measurable_integral_lem {f : Space2 n → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ y, 0 ≤ f y) (h : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) : Integrable f := by
  refine ⟨hf, ?_⟩
  have e : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) := fun y => Real.enorm_eq_ofReal (h0 y)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_eq_of_cont_lem_8 {f g : Space2 n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable fun y => f y * g y :=
  hf.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hgs)

private lemma sqrt_norm_le_lem_6 (v : Space2 n) : ‖v‖ ^ 2 ≤ matrixNormSumDef v := by
  have h0 : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef v) ^ 2 := by gcongr
    _ = matrixNormSumDef v := Real.sq_sqrt h0

private lemma deriv_norm_abs_le_lem_6 (f : Space2 n → ℝ) (y v : Space2 n) :
    |derivDef_60 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * matrixNormSumDef v / 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ f) y v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ :=
    (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 : ‖fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ := by
    have := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
    simpa [norm_smul] using this
  have h3 := sqrt_norm_le_lem_6 v
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := norm_nonneg _
  unfold derivDef_60
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma cont_eq_zero_lem_6 (f : Space2 n → ℝ) (y : Space2 n) : derivDef_60 f y 0 = 0 := by
  simp [derivDef_60]

private lemma cont_eq_lem_182 {u : Space2 n → ℝ} (hu : ContDiff ℝ ∞ u) (v : Space2 n) :
    Continuous fun y => diffDerivDef u y v := by
  have h := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ u y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ u y (I • v) := h.clm_apply continuous_const
  exact ((continuous_ofReal.comp h1).sub (continuous_const.mul (continuous_ofReal.comp h2))).div_const 2

private lemma cont_eq_lem_150 {θ : Space2 n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : Space2 n) :
    Continuous fun y => derivDef_8 θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ θ y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ θ y (I • v) := h.clm_apply continuous_const
  exact (h1.sub (continuous_const.mul h2)).div_const 2

private lemma convex_measure_eq_lem_3380 {θ : Space2 n → ℂ} (hθ : HasCompactSupport θ) (v : Space2 n) :
    HasCompactSupport fun y => derivDef_8 θ y v := by
  have h := hθ.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : Space2 n →L[ℝ] ℂ => (L v - I * L (I • v)) / 2) (by simp)

private lemma convex_measure_eq_of_cont_lem_40 {u : Space2 n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun p : Space2 n × Space2 n => derivDef_60 u p.1 p.2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := h1.continuous_fderiv (by simp)
  unfold derivDef_60
  have a : Continuous fun p : Space2 n × Space2 n => fderiv ℝ (fderiv ℝ u) p.1 p.2 p.2 :=
    ((h2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have b : Continuous fun p : Space2 n × Space2 n => fderiv ℝ (fderiv ℝ u) p.1 (I • p.2) (I • p.2) :=
    ((h2.comp continuous_fst).clm_apply (continuous_snd.const_smul I)).clm_apply
      (continuous_snd.const_smul I)
  exact (a.add b).div_const 4

private lemma cont_eq_lem_56 : Continuous (matrixNormSumDef : Space2 n → ℝ) := by
  unfold matrixNormSumDef
  fun_prop

private lemma norm_sum_le_lem_42 (a b : Space2 n) : ‖∑ j, a j * b j‖ ^ 2 ≤ matrixNormSumDef a * matrixNormSumDef b := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = matrixNormSumDef a * matrixNormSumDef b := rfl

theorem convex_measure_prop_of_compact_lem (hW : IsNormSumIntegralEqZeroPred) {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω)
    {φ₀ φ ψ : Space2 n → ℝ} (h_step_hyp_53194 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ derivDef_60 φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_le_hyp_790 : ∀ y ∈ Ω, ∀ v, derivDef_60 φ₀ y v + 2 * matrixNormSumDef (fun j => derivDef_8 (fun z => (ψ z : ℂ)) y (convexMeasureDef_898 j)) * matrixNormSumDef v ≤
      derivDef_60 φ y v)
    {C : Set (Space2 n)} (hC : IsCompact C) (h_subset_hyp_54 : C ⊆ Ω)
    {χ : Space2 n → ℝ} (hχ : IsSuppSubsetPred4 Ω fun z => (χ z : ℂ)) (h_step_hyp_23344 : ∀ᶠ z in 𝓝ˢ C, χ z = 1)
    (α : Space2 n → Space2 n) (t : Space2 n → ℂ) (γ : Fin n → Fin n → Space2 n → ℂ)
    (hα : AEStronglyMeasurable α volume) (ht : AEStronglyMeasurable t volume)
    (hγ : ∀ j k, AEStronglyMeasurable (γ j k) volume)
    (h_step_hyp_32828 : ∀ y ∉ C, α y = 0) (h_step_hyp_48720 : ∀ y ∉ C, t y = 0) (h_step_hyp_6172 : ∀ y ∉ C, ∀ j k, γ j k y = 0)
    (h_step_hyp_9590 : ∫⁻ y, ENNReal.ofReal (matrixNormSumDef (α y)) < ⊤) (h_step_hyp_16722 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2) < ⊤)
    (h_le_hyp_1166 : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2) < ⊤)
    (hT : ∀ θ, IsSuppSubsetPred4 Ω θ → ∫ y, (∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, IsSuppSubsetPred4 Ω θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * derivDef_32 θ y (convexMeasureDef_898 j) - α y j * derivDef_32 θ y (convexMeasureDef_898 k))) :
    ∫⁻ y, ENNReal.ofReal (derivDef_60 φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
  classical
  obtain ⟨hχs, h_step_hyp_18932, h_ne_zero_hyp_686⟩ := hχ
  have hsupp : Function.support (fun z => (χ z : ℂ)) = Function.support χ := by
    ext z; simp
  have h_step_hyp_45468 : ContDiff ℝ ∞ χ := by
    have := (Complex.reCLM.contDiff (n := ∞)).comp hχs
    simpa [Function.comp_def] using this
  have h_supp_subset_hyp_4 : tsupport χ ⊆ Ω := by
    simpa [tsupport, hsupp] using h_ne_zero_hyp_686
  set h_step_hyp_12094 : Space2 n → ℝ := fun y => φ y * χ y with hφt
  set h_step_hyp_48414 : Space2 n → ℝ := fun y => ψ y * χ y with h_step_hyp_2088
  have h_step_hyp_18162 : ContDiff ℝ ∞ h_step_hyp_12094 := convex_measure_eq_of_supp_lem_2 h_step_hyp_61992 hφ h_step_hyp_45468 h_supp_subset_hyp_4
  have h_step_hyp_55188 : ContDiff ℝ ∞ h_step_hyp_48414 := convex_measure_eq_of_supp_lem_2 h_step_hyp_61992 hψ h_step_hyp_45468 h_supp_subset_hyp_4
  have h_deriv_hyp_22 : ∀ y, DifferentiableAt ℝ h_step_hyp_12094 y := fun y => (h_step_hyp_18162.differentiable (by simp)).differentiableAt
  have hdψ : ∀ y, DifferentiableAt ℝ h_step_hyp_48414 y := fun y => (h_step_hyp_55188.differentiable (by simp)).differentiableAt
  have hloc : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => h_step_hyp_23344.filter_mono (nhds_le_nhdsSet hy)
  have h_step_hyp_4032 : ∀ y ∈ C, h_step_hyp_12094 =ᶠ[𝓝 y] φ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hφt, hz]
  have h_norm_mem_hyp_6 : ∀ y ∈ C, h_step_hyp_48414 =ᶠ[𝓝 y] ψ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [h_step_hyp_2088, hz]
  have h_step_hyp_6570 : ∀ y ∈ C, h_step_hyp_12094 y = φ y := fun y hy => (h_step_hyp_4032 y hy).eq_of_nhds
  have h_step_hyp_34334 : ∀ y ∈ C, h_step_hyp_48414 y = ψ y := fun y hy => (h_norm_mem_hyp_6 y hy).eq_of_nhds
  set d : Fin n → Space2 n → ℂ := fun j y => diffDerivDef h_step_hyp_12094 y (convexMeasureDef_898 j) - diffDerivDef h_step_hyp_48414 y (convexMeasureDef_898 j) with hd
  have hdc : ∀ j, Continuous (d j) := fun j =>
    (cont_eq_lem_182 h_step_hyp_18162 (convexMeasureDef_898 j)).sub (cont_eq_lem_182 h_step_hyp_55188 (convexMeasureDef_898 j))
  set β : Space2 n → ℂ := fun y => ∑ j, α y j * d j y - t y * (Real.exp (h_step_hyp_48414 y) : ℂ) with hβ
  have core_arithmetic_lt_lem_330 : ∀ f : Space2 n → ℝ, Continuous f → ∃ M, ∀ y ∈ C, |f y| ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩
  have h_measurable_hyp_12 : ∀ j, AEStronglyMeasurable (fun y => α y j) volume := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have h_prod_hyp_2 : ∀ (v : Space2 n) j, ‖v j‖ ^ 2 ≤ matrixNormSumDef v := fun v j =>
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  have h_step_hyp_46254 : ∀ v : Space2 n, 0 ≤ matrixNormSumDef v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have h_eq_hyp_1476 : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    convex_measure_prop_of_euclid_measurable_lem (h_measurable_hyp_12 j) (lt_of_le_of_lt
      (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h_prod_hyp_2 (α y) j)) h_step_hyp_9590)
  have hmt : MemLp t 2 := convex_measure_prop_of_euclid_measurable_lem ht h_step_hyp_16722
  have h_step_hyp_49432 : ∀ j k, MemLp (γ j k) 2 := fun j k => convex_measure_prop_of_euclid_measurable_lem (hγ j k) (h_le_hyp_1166 j k)
  have h_integrable_hyp_174 : Integrable fun y => matrixNormSumDef (α y) :=
    integrable_prop_of_measurable_integral_lem (cont_eq_lem_56.comp_aestronglyMeasurable hα) (fun y => h_step_hyp_46254 _) h_step_hyp_9590
  have h_le_hyp_15188 : Integrable fun y => ‖t y‖ ^ 2 :=
    integrable_prop_of_measurable_integral_lem (ht.norm.pow 2) (fun y => by positivity) h_step_hyp_16722
  have h_integrable_hyp_84 : ∀ j k, Integrable fun y => ‖γ j k y‖ ^ 2 := fun j k =>
    integrable_prop_of_measurable_integral_lem ((hγ j k).norm.pow 2) (fun y => by positivity) (h_le_hyp_1166 j k)
  obtain ⟨MatrixLinearNs1644, h_log_hyp_324⟩ := core_arithmetic_lt_lem_330 (fun y => ∑ j, ‖d j y‖) (continuous_finsetSum _ fun j _ => (hdc j).norm)
  obtain ⟨h_eq_hyp_6944, h_exp_hyp_50⟩ := core_arithmetic_lt_lem_330 (fun y => Real.exp (h_step_hyp_48414 y)) (Real.continuous_exp.comp h_step_hyp_55188.continuous)
  set M' : ℝ := max (max MatrixLinearNs1644 h_eq_hyp_6944) 0 with hM'
  have h_log_hyp_264 : ∀ y, ‖β y‖ ≤ M' * (∑ j, ‖α y j‖ + ‖t y‖) := by
    intro y
    by_cases hy : y ∈ C
    · have h1 : ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (h_step_hyp_48414 y) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq (by simp))) ?_)
        simp [abs_of_pos (Real.exp_pos _)]
      have hd' : ∀ j, ‖d j y‖ ≤ M' := fun j => by
        have := h_log_hyp_324 y hy
        have h2 : ‖d j y‖ ≤ ∑ i, ‖d i y‖ :=
          Finset.single_le_sum (f := fun i => ‖d i y‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        have h3 : ∑ i, ‖d i y‖ ≤ |∑ i, ‖d i y‖| := le_abs_self _
        have : MatrixLinearNs1644 ≤ M' := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have matrix_linear_eq_zero_lem_1192 : Real.exp (h_step_hyp_48414 y) ≤ M' := by
        have := h_exp_hyp_50 y hy
        rw [abs_of_pos (Real.exp_pos _)] at this
        exact this.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      calc ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (h_step_hyp_48414 y) := h1
        _ ≤ ∑ j, ‖α y j‖ * M' + ‖t y‖ * M' := by
          gcongr with j
          exact hd' j
        _ = M' * (∑ j, ‖α y j‖ + ‖t y‖) := by rw [← Finset.sum_mul]; ring
    · have : β y = 0 := by simp [hβ, h_step_hyp_32828 y hy, h_step_hyp_48720 y hy]
      rw [this, norm_zero]
      have : 0 ≤ M' := le_max_right _ _
      positivity
  have h_step_hyp_7330 : AEStronglyMeasurable β volume := by
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun j y => α y j * d j y) _ fun j _ => ?_).sub ?_
    · exact (h_measurable_hyp_12 j).mul (hdc j).aestronglyMeasurable
    · exact ht.mul (continuous_ofReal.comp (Real.continuous_exp.comp h_step_hyp_55188.continuous)).aestronglyMeasurable
  have h_log_le_hyp_288 : MemLp β 2 := by
    have hg : MemLp (fun y => M' * (∑ j, ‖α y j‖ + ‖t y‖)) 2 :=
      ((memLp_finsetSum _ fun j _ => (h_eq_hyp_1476 j).norm).add hmt.norm).const_mul M'
    refine hg.of_le h_step_hyp_7330 (Eventually.of_forall fun y => (h_log_hyp_264 y).trans (le_of_eq ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ M' := le_max_right _ _
    positivity
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ C := fun y hy h_step_hyp_36306 => by
    have := hR h_step_hyp_36306
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hE : ContDiff ℝ ∞ fun y => (Real.exp (h_step_hyp_12094 y - h_step_hyp_48414 y) : ℂ) := by
    have := ofRealCLM.contDiff.comp ((h_step_hyp_18162.sub h_step_hyp_55188).exp)
    simpa [Function.comp_def] using this
  have h_integral_hyp_30 : ∀ θ, IsSuppSubsetPred4 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j) := by
    intro θ hθ
    obtain ⟨hθs, h_cont_hyp_32, -⟩ := hθ
    set ϑ : Space2 n → ℂ := fun y => (χ y : ℂ) * (θ y * (Real.exp (h_step_hyp_12094 y - h_step_hyp_48414 y) : ℂ)) with val_fld_2606
    have h_step_hyp_29962 : IsSuppSubsetPred4 Ω ϑ :=
      ⟨hχs.mul (hθs.mul hE), h_step_hyp_18932.mul_right, (tsupport_mul_subset_left).trans h_ne_zero_hyp_686⟩
    have PolynomialRingsNs244 : ∀ y, (∑ j, α y j * derivDef_8 ϑ y (convexMeasureDef_898 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j) + θ y * ∑ j, α y j * d j y := by
      intro y
      by_cases hy : y ∈ C
      · have matrix_linear_eq_of_mvpoly_poly_lem_12 : ϑ =ᶠ[𝓝 y] fun z => θ z * (Real.exp (h_step_hyp_12094 z - h_step_hyp_48414 z) : ℂ) := by
          filter_upwards [hloc y hy] with z hz
          simp [val_fld_2606, hz]
        have h_eq_hyp_7786 : DifferentiableAt ℝ θ y := (hθs.differentiable (by simp)).differentiableAt
        have h_tot_deg_le_hyp_34 : DifferentiableAt ℝ (fun z => (Real.exp (h_step_hyp_12094 z - h_step_hyp_48414 z) : ℂ)) y :=
          (hE.differentiable (by simp)).differentiableAt
        have h_step_hyp_28732 : ∀ j, derivDef_8 ϑ y (convexMeasureDef_898 j) = derivDef_8 θ y (convexMeasureDef_898 j) * (Real.exp (h_step_hyp_12094 y - h_step_hyp_48414 y) : ℂ) +
            θ y * ((Real.exp (h_step_hyp_12094 y - h_step_hyp_48414 y) : ℂ) * d j y) := by
          intro j
          rw [deriv_eq_lem_776 matrix_linear_eq_of_mvpoly_poly_lem_12, convex_measure_eq_of_diff_lem h_eq_hyp_7786 h_tot_deg_le_hyp_34,
            exp_eq_of_diff_lem (u := fun z => h_step_hyp_12094 z - h_step_hyp_48414 z) ((h_deriv_hyp_22 y).sub (hdψ y)), convex_measure_eq_of_diff_lem_2 (h_deriv_hyp_22 y) (hdψ y)]
        have h_le_hyp_11748 : (Real.exp (h_step_hyp_12094 y - h_step_hyp_48414 y) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add, h_step_hyp_6570 y hy, h_step_hyp_34334 y hy]
          simp
        simp only [h_step_hyp_28732, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (α y j * derivDef_8 θ y (convexMeasureDef_898 j) + θ y * (α y j * d j y)) * h_le_hyp_11748
      · simp [h_step_hyp_32828 y hy]
    have BinaryPolynomial : ∀ y, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = t y * θ y * (Real.exp (h_step_hyp_48414 y) : ℂ) := by
      intro y
      by_cases hy : y ∈ C
      · have h1 : χ y = 1 := (hloc y hy).self_of_nhds
        have h2 : (Real.exp (h_step_hyp_12094 y - h_step_hyp_48414 y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
            (Real.exp (h_step_hyp_48414 y) : ℂ) := by
          rw [← ofReal_mul, ← Real.exp_add, h_step_hyp_6570 y hy, h_step_hyp_34334 y hy]
          congr 2
          ring
        simp only [val_fld_2606, h1, ofReal_one, one_mul]
        linear_combination (t y * θ y) * h2
      · simp [h_step_hyp_48720 y hy]
    have key : ∫ y, (∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j) + θ y * ∑ j, α y j * d j y) =
        ∫ y, t y * θ y * (Real.exp (h_step_hyp_48414 y) : ℂ) := by
      have := hT ϑ h_step_hyp_29962
      rwa [integral_congr_ae (Eventually.of_forall PolynomialRingsNs244), integral_congr_ae (Eventually.of_forall BinaryPolynomial)] at this
    have IsCoreArithmeticLePred400 : Integrable fun y => ∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j) :=
      integrable_finsetSum _ fun j _ =>
        integrable_eq_of_cont_lem_8 (h_eq_hyp_1476 j) (cont_eq_lem_150 hθs _) (convex_measure_eq_lem_3380 h_cont_hyp_32 _)
    have polynomialRingsDef_1182 : Integrable fun y => θ y * ∑ j, α y j * d j y := by
      have : (fun y => θ y * ∑ j, α y j * d j y) = fun y => ∑ j, α y j * (θ y * d j y) := by
        funext y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun j _ =>
        integrable_eq_of_cont_lem_8 (h_eq_hyp_1476 j) (hθs.continuous.mul (hdc j)) h_cont_hyp_32.mul_right
    have coreArithmeticDef_2008 : Integrable fun y => t y * θ y * (Real.exp (h_step_hyp_48414 y) : ℂ) := by
      have : (fun y => t y * θ y * (Real.exp (h_step_hyp_48414 y) : ℂ)) =
          fun y => t y * (θ y * (Real.exp (h_step_hyp_48414 y) : ℂ)) := by
        funext y; ring
      rw [this]
      exact integrable_eq_of_cont_lem_8 hmt
        (hθs.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp h_step_hyp_55188.continuous)))
        h_cont_hyp_32.mul_right
    have h_eq_hyp_3984 : (fun y => β y * θ y) =
        fun y => θ y * ∑ j, α y j * d j y - t y * θ y * (Real.exp (h_step_hyp_48414 y) : ℂ) := by
      funext y
      simp only [hβ]
      ring
    rw [h_eq_hyp_3984, integral_sub polynomialRingsDef_1182 coreArithmeticDef_2008, ← key, integral_add IsCoreArithmeticLePred400 polynomialRingsDef_1182]
    ring
  have h_integral_hyp_40 : ∀ θ, IsSuppSubsetPred4 univ θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * derivDef_32 θ y (convexMeasureDef_898 j) - α y j * derivDef_32 θ y (convexMeasureDef_898 k)) := by
    intro θ hθ j k
    obtain ⟨hθs, h_cont_hyp_32, -⟩ := hθ
    set ϑ : Space2 n → ℂ := fun y => (χ y : ℂ) * θ y with val_fld_2606
    have h_step_hyp_29962 : IsSuppSubsetPred4 Ω ϑ := ⟨hχs.mul hθs, h_step_hyp_18932.mul_right, (tsupport_mul_subset_left).trans h_ne_zero_hyp_686⟩
    have CoreArithmeticNs1878 : ∀ y, γ j k y * ϑ y = γ j k y * θ y := by
      intro y
      by_cases hy : y ∈ C
      · simp [val_fld_2606, (hloc y hy).self_of_nhds]
      · simp [h_step_hyp_6172 y hy]
    have IsValProdExistsPred : ∀ y, α y k * derivDef_32 ϑ y (convexMeasureDef_898 j) - α y j * derivDef_32 ϑ y (convexMeasureDef_898 k) =
        α y k * derivDef_32 θ y (convexMeasureDef_898 j) - α y j * derivDef_32 θ y (convexMeasureDef_898 k) := by
      intro y
      by_cases hy : y ∈ C
      · have matrix_linear_eq_of_mvpoly_poly_lem_12 : ϑ =ᶠ[𝓝 y] θ := by
          filter_upwards [hloc y hy] with z hz
          simp [val_fld_2606, hz]
        rw [convex_measure_eq_lem_4202 matrix_linear_eq_of_mvpoly_poly_lem_12, convex_measure_eq_lem_4202 matrix_linear_eq_of_mvpoly_poly_lem_12]
      · simp [h_step_hyp_32828 y hy]
    have := hS ϑ h_step_hyp_29962 j k
    rwa [integral_congr_ae (Eventually.of_forall CoreArithmeticNs1878), integral_congr_ae (Eventually.of_forall IsValProdExistsPred)] at this
  have h_le_hyp_7008 := hW n h_step_hyp_12094 (fun j y => α y j) β γ R h_step_hyp_18162 h_eq_hyp_1476 h_log_le_hyp_288 h_step_hyp_49432
    (fun y hy => ⟨by simp [hβ, h_step_hyp_32828 y (hout y hy), h_step_hyp_48720 y (hout y hy)],
      fun j => ⟨by simp [h_step_hyp_32828 y (hout y hy)], fun k => h_step_hyp_6172 y (hout y hy) j k⟩⟩)
    (fun θ hθ => ⟨h_integral_hyp_30 θ hθ, h_integral_hyp_40 θ hθ⟩)
  set e : Space2 n → ℝ := fun y => Real.exp (-h_step_hyp_12094 y) with he
  have artin_galois_eq_lem_7246 : Continuous e := Real.continuous_exp.comp h_step_hyp_18162.continuous.neg
  set CoreArithmeticNs1898 : Space2 n → ℝ := fun y => 2 * matrixNormSumDef (fun j => diffDerivDef h_step_hyp_48414 y (convexMeasureDef_898 j)) * e y with hFa
  have h_cont_hyp_256 : Continuous CoreArithmeticNs1898 :=
    (continuous_const.mul (cont_eq_lem_56.comp (continuous_pi fun j => cont_eq_lem_182 h_step_hyp_55188 (convexMeasureDef_898 j)))).mul artin_galois_eq_lem_7246
  set CombinatoricsGraphNs938 : Space2 n → ℝ := fun y => Real.exp (-(h_step_hyp_12094 y - 2 * h_step_hyp_48414 y)) with h_has_deriv_hyp_4
  have h_cont_hyp_232 : Continuous CombinatoricsGraphNs938 :=
    Real.continuous_exp.comp ((h_step_hyp_18162.continuous.sub (continuous_const.mul h_step_hyp_55188.continuous)).neg)
  set S : Space2 n → ℝ := fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 with hS'
  have hS0 : ∀ y, 0 ≤ S y := fun y => by positivity
  have hIS : Integrable S :=
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h_integrable_hyp_84 j k).div_const 2
  have h_step_hyp_17964 : ∀ (F g : Space2 n → ℝ), Continuous F → Integrable g → (∀ y, 0 ≤ g y) →
      (∀ y ∉ C, g y = 0) → Integrable fun y => F y * g y := by
    intro F g hF hg hg0 h_poly_hyp_80
    obtain ⟨M, hM⟩ := core_arithmetic_lt_lem_330 F hF
    refine Integrable.mono' (hg.const_mul M) (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
      exact mul_le_mul_of_nonneg_right (hM y hy) (hg0 y)
    · simp [h_poly_hyp_80 y hy]
  have h_step_hyp_63248 : ∀ y ∉ C, matrixNormSumDef (α y) = 0 := fun y hy => by simp [h_step_hyp_32828 y hy, matrixNormSumDef]
  have coreArithmeticDef_2786 : Integrable fun y => CoreArithmeticNs1898 y * matrixNormSumDef (α y) :=
    h_step_hyp_17964 CoreArithmeticNs1898 _ h_cont_hyp_256 h_integrable_hyp_174 (fun y => h_step_hyp_46254 _) h_step_hyp_63248
  have h_integrable_hyp_102 : Integrable fun y => CombinatoricsGraphNs938 y * ‖t y‖ ^ 2 :=
    h_step_hyp_17964 CombinatoricsGraphNs938 _ h_cont_hyp_232 h_le_hyp_15188 (fun y => by positivity) (fun y hy => by simp [h_step_hyp_48720 y hy])
  have matrixLinearDef_1556 : Integrable fun y => e y * S y :=
    h_step_hyp_17964 e S artin_galois_eq_lem_7246 hIS hS0 (fun y hy => by simp [hS', h_step_hyp_6172 y hy])
  have val_fld_5152 : Continuous (fderiv ℝ (fderiv ℝ h_step_hyp_12094)) :=
    (h_step_hyp_18162.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      (by simp)
  have h_integrable_hyp_98 : Integrable fun y => derivDef_60 h_step_hyp_12094 y (α y) * e y := by
    have hb := h_step_hyp_17964 (fun y => ‖fderiv ℝ (fderiv ℝ h_step_hyp_12094) y‖ * e y / 2) _ ((val_fld_5152.norm.mul artin_galois_eq_lem_7246).div_const 2)
      h_integrable_hyp_174 (fun y => h_step_hyp_46254 _) h_step_hyp_63248
    refine Integrable.mono' hb (((convex_measure_eq_of_cont_lem_40 h_step_hyp_18162).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hα)).mul artin_galois_eq_lem_7246.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := deriv_norm_abs_le_lem_6 h_step_hyp_12094 y (α y)
    have he0 : 0 < e y := Real.exp_pos _
    calc |derivDef_60 h_step_hyp_12094 y (α y)| * e y ≤ ‖fderiv ℝ (fderiv ℝ h_step_hyp_12094) y‖ * matrixNormSumDef (α y) / 2 * e y := by gcongr
      _ = ‖fderiv ℝ (fderiv ℝ h_step_hyp_12094) y‖ * e y / 2 * matrixNormSumDef (α y) := by ring
  have CoreArithmeticNs1878 : ∀ y, (‖β y - ∑ j, derivDef_8 (fun z => (h_step_hyp_12094 z : ℂ)) y (convexMeasureDef_898 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_step_hyp_12094 y) ≤
      CoreArithmeticNs1898 y * matrixNormSumDef (α y) + 2 * (CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) + e y * S y := by
    intro y
    by_cases hy : y ∈ C
    · have h_step_hyp_58978 : ∀ j, derivDef_8 (fun z => (h_step_hyp_12094 z : ℂ)) y (convexMeasureDef_898 j) = diffDerivDef h_step_hyp_12094 y (convexMeasureDef_898 j) := fun j =>
        convex_measure_eq_of_diff_lem_28 (h_deriv_hyp_22 y) _
      set a : ℂ := ∑ j, α y j * diffDerivDef h_step_hyp_48414 y (convexMeasureDef_898 j) with ha
      set b : ℂ := t y * (Real.exp (h_step_hyp_48414 y) : ℂ) with hb
      have hx : β y - ∑ j, derivDef_8 (fun z => (h_step_hyp_12094 z : ℂ)) y (convexMeasureDef_898 j) * α y j = -(a + b) := by
        have h1 : ∑ j, diffDerivDef h_step_hyp_12094 y (convexMeasureDef_898 j) * α y j = ∑ j, α y j * diffDerivDef h_step_hyp_12094 y (convexMeasureDef_898 j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [hβ, hd, h_step_hyp_58978, h1, ha, hb, mul_sub, Finset.sum_sub_distrib]
        ring
      have hna : ‖a‖ ^ 2 ≤ matrixNormSumDef (α y) * matrixNormSumDef (fun j => diffDerivDef h_step_hyp_48414 y (convexMeasureDef_898 j)) :=
        norm_sum_le_lem_42 (α y) (fun j => diffDerivDef h_step_hyp_48414 y (convexMeasureDef_898 j))
      have hnb : ‖b‖ = ‖t y‖ * Real.exp (h_step_hyp_48414 y) := by
        rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hab : ‖-(a + b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        rw [norm_neg]
        have := norm_add_le a b
        have h0 : 0 ≤ ‖a + b‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
      have h_step_hyp_20930 : CombinatoricsGraphNs938 y = Real.exp (h_step_hyp_48414 y) ^ 2 * e y := by
        simp only [h_has_deriv_hyp_4, he, sq, ← Real.exp_add]
        congr 1
        ring
      have he0 : 0 ≤ e y := (Real.exp_pos _).le
      rw [hx, h_step_hyp_20930]
      have key : ‖-(a + b)‖ ^ 2 ≤ 2 * (matrixNormSumDef (α y) * matrixNormSumDef (fun j => diffDerivDef h_step_hyp_48414 y (convexMeasureDef_898 j))) +
          2 * (‖t y‖ ^ 2 * Real.exp (h_step_hyp_48414 y) ^ 2) := by
        have : ‖b‖ ^ 2 = ‖t y‖ ^ 2 * Real.exp (h_step_hyp_48414 y) ^ 2 := by rw [hnb]; ring
        linarith
      have : (‖-(a + b)‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_step_hyp_12094 y) =
          ‖-(a + b)‖ ^ 2 * e y + e y * S y := by
        simp only [he, hS']
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_right key he0
      simp only [hFa]
      nlinarith
    · have h_ne_zero_hyp_1696 : β y = 0 := by simp [hβ, h_step_hyp_32828 y hy, h_step_hyp_48720 y hy]
      simp [h_ne_zero_hyp_1696, h_step_hyp_32828 y hy, h_step_hyp_48720 y hy, matrixNormSumDef, hS', he, h_step_hyp_6172 y hy]
  have IsValProdExistsPred : ∀ y, derivDef_60 φ₀ y (α y) * Real.exp (-φ y) + CoreArithmeticNs1898 y * matrixNormSumDef (α y) ≤ derivDef_60 h_step_hyp_12094 y (α y) * e y ∧
      0 ≤ derivDef_60 φ₀ y (α y) * Real.exp (-φ y) := by
    intro y
    by_cases hy : y ∈ C
    · have hl : derivDef_60 h_step_hyp_12094 y (α y) = derivDef_60 φ y (α y) := complex_analytic_eq_lem_344 (h_step_hyp_4032 y hy) _
      have hr : (fun j => diffDerivDef h_step_hyp_48414 y (convexMeasureDef_898 j)) = fun j => derivDef_8 (fun z => (ψ z : ℂ)) y (convexMeasureDef_898 j) := by
        funext j
        rw [← convex_measure_eq_of_diff_lem_28 (hdψ y)]
        exact deriv_eq_lem_776 (by filter_upwards [h_norm_mem_hyp_6 y hy] with z hz; simp [hz]) _
      have h1 := h_le_hyp_790 y (h_subset_hyp_54 hy) (α y)
      have hE : 0 < Real.exp (-φ y) := Real.exp_pos _
      refine ⟨?_, mul_nonneg (hφ₀ y (h_subset_hyp_54 hy) _) hE.le⟩
      simp only [hFa, he, hl, h_step_hyp_6570 y hy, hr]
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    · rw [h_step_hyp_32828 y hy]
      simp [cont_eq_zero_lem_6, matrixNormSumDef]
  have hW' : ∫ y, derivDef_60 h_step_hyp_12094 y (α y) * e y ≤ ∫ y, (‖β y - ∑ j, derivDef_8 (fun z => (h_step_hyp_12094 z : ℂ)) y (convexMeasureDef_898 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_step_hyp_12094 y) := h_le_hyp_7008
  have IR : Integrable fun y => CoreArithmeticNs1898 y * matrixNormSumDef (α y) + 2 * (CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) + e y * S y :=
    (coreArithmeticDef_2786.add (h_integrable_hyp_102.const_mul 2)).add matrixLinearDef_1556
  have h2 : ∫ y, (‖β y - ∑ j, derivDef_8 (fun z => (h_step_hyp_12094 z : ℂ)) y (convexMeasureDef_898 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_step_hyp_12094 y) ≤
      ∫ y, (CoreArithmeticNs1898 y * matrixNormSumDef (α y) + 2 * (CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) + e y * S y) :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) IR (Eventually.of_forall CoreArithmeticNs1878)
  have h3 : ∫ y, (derivDef_60 h_step_hyp_12094 y (α y) * e y - CoreArithmeticNs1898 y * matrixNormSumDef (α y)) ≤
      2 * (∫ y, CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
    rw [integral_sub h_integrable_hyp_98 coreArithmeticDef_2786]
    have h_integrable_hyp_92 : Integrable fun y => CoreArithmeticNs1898 y * matrixNormSumDef (α y) + 2 * (CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) := coreArithmeticDef_2786.add (h_integrable_hyp_102.const_mul 2)
    have h_integrable_hyp_144 : Integrable fun y => 2 * (CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) := h_integrable_hyp_102.const_mul 2
    have matrix_linear_le_lem_506 : ∫ y, (CoreArithmeticNs1898 y * matrixNormSumDef (α y) + 2 * (CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) + e y * S y) =
        (∫ y, CoreArithmeticNs1898 y * matrixNormSumDef (α y)) + 2 * (∫ y, CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
      rw [integral_add h_integrable_hyp_92 matrixLinearDef_1556, integral_add coreArithmeticDef_2786 h_integrable_hyp_144, integral_const_mul]
    have := hW'.trans (h2.trans matrix_linear_le_lem_506.le)
    linarith
  have h_le_hyp_7124 : ∀ y, 0 ≤ derivDef_60 h_step_hyp_12094 y (α y) * e y - CoreArithmeticNs1898 y * matrixNormSumDef (α y) := fun y => by
    linarith [(IsValProdExistsPred y).1, (IsValProdExistsPred y).2]
  have h_step_hyp_61742 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) =
      ENNReal.ofReal (∫ y, CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_integrable_hyp_102 (Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · simp only [h_has_deriv_hyp_4, h_step_hyp_6570 y hy, h_step_hyp_34334 y hy]
      ring_nf
    · simp [h_step_hyp_48720 y hy]
  have h_deriv_eq_hyp_16 : (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 =
      ENNReal.ofReal (∫ y, e y * S y) := by
    rw [ofReal_integral_eq_lintegral_ofReal matrixLinearDef_1556 (Eventually.of_forall fun y => by positivity)]
    have hm : ∀ j k, AEMeasurable (fun y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) volume := fun j k =>
      (((hγ j k).norm.pow 2).mul artin_galois_eq_lem_7246.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hc : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y) := fun j k => lintegral_congr fun y => by
      by_cases hy : y ∈ C
      · simp only [he, h_step_hyp_6570 y hy]
      · simp [h_step_hyp_6172 y hy j k]
    simp_rw [hc]
    have matrix_linear_exists_lem_288 : ∀ y, ENNReal.ofReal (e y * S y) =
        (∑ j, ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) * 2⁻¹ := by
      intro y
      have h' : (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) = (∑ j, ∑ k, ‖γ j k y‖ ^ 2) * e y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      have : e y * S y = (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) / 2 := by
        rw [h']
        simp only [hS']
        ring
      rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [lintegral_congr matrix_linear_exists_lem_288, lintegral_mul_const' _ _ (by simp), div_eq_mul_inv,
      lintegral_finsetSum' (f := fun j y => ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _
        fun j _ => Finset.aemeasurable_fun_sum _ fun k _ => hm j k]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_finsetSum' (f := fun k y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _ fun k _ => hm j k).symm
  have h_eq_hyp_5220 : 0 ≤ ∫ y, CombinatoricsGraphNs938 y * ‖t y‖ ^ 2 := integral_nonneg fun y => by positivity
  have h_step_hyp_55716 : 0 ≤ ∫ y, e y * S y := integral_nonneg fun y => by positivity
  calc ∫⁻ y, ENNReal.ofReal (derivDef_60 φ₀ y (α y) * Real.exp (-φ y))
      ≤ ∫⁻ y, ENNReal.ofReal (derivDef_60 h_step_hyp_12094 y (α y) * e y - CoreArithmeticNs1898 y * matrixNormSumDef (α y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by linarith [(IsValProdExistsPred y).1])
    _ = ENNReal.ofReal (∫ y, (derivDef_60 h_step_hyp_12094 y (α y) * e y - CoreArithmeticNs1898 y * matrixNormSumDef (α y))) :=
        (ofReal_integral_eq_lintegral_ofReal (h_integrable_hyp_98.sub coreArithmeticDef_2786) (Eventually.of_forall h_le_hyp_7124)).symm
    _ ≤ ENNReal.ofReal (2 * (∫ y, CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) + ∫ y, e y * S y) := ENNReal.ofReal_le_ofReal h3
    _ = 2 * ENNReal.ofReal (∫ y, CombinatoricsGraphNs938 y * ‖t y‖ ^ 2) + ENNReal.ofReal (∫ y, e y * S y) := by
        rw [ENNReal.ofReal_add (by positivity) h_step_hyp_55716, ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = _ := by rw [h_step_hyp_61742, h_deriv_eq_hyp_16]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1878
