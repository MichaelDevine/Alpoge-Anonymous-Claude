import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace aux_sym_5167.AuxNs5459.MeasurableMeasureNs108

variable {n : ℕ}

private lemma aux_lem_19109 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {u θ : AuxStruct22 n → 𝔸} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Ω) : ContDiff ℝ ∞ fun y => u y * θ y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact (hu.contDiffAt (h_step_54887.mem_nhds hy)).mul hθ.contDiffAt
  · have h0 : θ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hs h))
    have : (fun y => u y * θ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

private lemma eq_of_nhds_lem_4 {f g : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 n) :
    aux_sym_3547 f y v = aux_sym_3547 g y v := by
  unfold aux_sym_3547
  rw [h.fderiv.fderiv_eq]

private lemma eq_of_nhds_lem_11 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 n) :
    aux_sym_310 f y v = aux_sym_310 g y v := by
  unfold aux_sym_310
  rw [h.fderiv_eq]

private lemma eq_of_complex_nhds_lem_6 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 n) :
    aux_sym_1609 f y v = aux_sym_1609 g y v := by
  unfold aux_sym_1609
  rw [h.fderiv_eq]

private def complexDef_197 (u : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) : ℂ :=
  ((fderiv ℝ u y v : ℂ) - I * (fderiv ℝ u y (I • v) : ℂ)) / 2

private lemma complex_eq_of_deriv_lem_2 {u : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hu : DifferentiableAt ℝ u y) (v : AuxStruct22 n) :
    aux_sym_310 (fun z => (u z : ℂ)) y v = complexDef_197 u y v := by
  have : fderiv ℝ (fun z => (u z : ℂ)) y = ofRealCLM.comp (fderiv ℝ u y) :=
    (ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
  simp [aux_sym_310, complexDef_197, this]

private lemma aux_sym_754 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : AuxStruct22 n) :
    aux_sym_310 (fun z => f z * g z) y v = aux_sym_310 f y v * g y + f y * aux_sym_310 g y v := by
  have : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := fderiv_mul hf hg
  simp only [aux_sym_310, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma complex_exp_eq_of_deriv_lem_2 {u : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hu : DifferentiableAt ℝ u y) (v : AuxStruct22 n) :
    aux_sym_310 (fun z => (Real.exp (u z) : ℂ)) y v = Real.exp (u y) * complexDef_197 u y v := by
  rw [complex_eq_of_deriv_lem_2 (hu.exp) v]
  have : fderiv ℝ (fun z => Real.exp (u z)) y = Real.exp (u y) • fderiv ℝ u y := by
    simpa using (hu.hasFDerivAt.exp).fderiv
  simp only [complexDef_197, this, ContinuousLinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma eq_of_deriv_lem {u w : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hu : DifferentiableAt ℝ u y)
    (hw : DifferentiableAt ℝ w y) (v : AuxStruct22 n) : complexDef_197 (fun z => u z - w z) y v = complexDef_197 u y v - complexDef_197 w y v := by
  have : fderiv ℝ (fun z => u z - w z) y = fderiv ℝ u y - fderiv ℝ w y := fderiv_sub hu hw
  simp only [complexDef_197, this, ContinuousLinearMap.sub_apply, ofReal_sub]
  ring

private lemma of_measurable_measure_lem_2 {f : AuxStruct22 n → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) < ⊤) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  have e : ∀ y, ‖‖f y‖ ^ 2‖ₑ = ENNReal.ofReal (‖f y‖ ^ 2) := fun y => Real.enorm_eq_ofReal (by positivity)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_of_measurable_measure_lem_4 {f : AuxStruct22 n → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ y, 0 ≤ f y) (h : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) : Integrable f := by
  refine ⟨hf, ?_⟩
  have e : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) := fun y => Real.enorm_eq_ofReal (h0 y)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma integrable_of_complex_continuous_lem_6 {f g : AuxStruct22 n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable fun y => f y * g y :=
  hf.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hgs)

private lemma norm_le_lem_191 (v : AuxStruct22 n) : ‖v‖ ^ 2 ≤ aux_sym_1914 v := by
  have h0 : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 v) ^ 2 := by gcongr
    _ = aux_sym_1914 v := Real.sq_sqrt h0

private lemma deriv_norm_le_lem_9 (f : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) :
    |aux_sym_3547 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * aux_sym_1914 v / 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ f) y v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ :=
    (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 : ‖fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ := by
    have := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
    simpa [norm_smul] using this
  have h3 := norm_le_lem_191 v
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := norm_nonneg _
  unfold aux_sym_3547
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma aux_eq_zero_lem_1382 (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : aux_sym_3547 f y 0 = 0 := by
  simp [aux_sym_3547]

private lemma continuous_lem_106 {u : AuxStruct22 n → ℝ} (hu : ContDiff ℝ ∞ u) (v : AuxStruct22 n) :
    Continuous fun y => complexDef_197 u y v := by
  have h := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ u y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ u y (I • v) := h.clm_apply continuous_const
  exact ((continuous_ofReal.comp h1).sub (continuous_const.mul (continuous_ofReal.comp h2))).div_const 2

private lemma continuous_of_complex_lem_21 {θ : AuxStruct22 n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : AuxStruct22 n) :
    Continuous fun y => aux_sym_310 θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ θ y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ θ y (I • v) := h.clm_apply continuous_const
  exact (h1.sub (continuous_const.mul h2)).div_const 2

private lemma of_complex_lem_395 {θ : AuxStruct22 n → ℂ} (hθ : HasCompactSupport θ) (v : AuxStruct22 n) :
    HasCompactSupport fun y => aux_sym_310 θ y v := by
  have h := hθ.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : AuxStruct22 n →L[ℝ] ℂ => (L v - I * L (I • v)) / 2) (by simp)

private lemma continuous_lem_129 {u : AuxStruct22 n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun p : AuxStruct22 n × AuxStruct22 n => aux_sym_3547 u p.1 p.2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := h1.continuous_fderiv (by simp)
  unfold aux_sym_3547
  have a : Continuous fun p : AuxStruct22 n × AuxStruct22 n => fderiv ℝ (fderiv ℝ u) p.1 p.2 p.2 :=
    ((h2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have b : Continuous fun p : AuxStruct22 n × AuxStruct22 n => fderiv ℝ (fderiv ℝ u) p.1 (I • p.2) (I • p.2) :=
    ((h2.comp continuous_fst).clm_apply (continuous_snd.const_smul I)).clm_apply
      (continuous_snd.const_smul I)
  exact (a.add b).div_const 4

private lemma continuous_lem_26 : Continuous (aux_sym_1914 : AuxStruct22 n → ℝ) := by
  unfold aux_sym_1914
  fun_prop

private lemma norm_sum_le_lem_9 (a b : AuxStruct22 n) : ‖∑ j, a j * b j‖ ^ 2 ≤ aux_sym_1914 a * aux_sym_1914 b := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = aux_sym_1914 a * aux_sym_1914 b := rfl

theorem integral_norm_le_of_measurable_lem_2 (hW : integralComplexNormDef) {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω)
    {φ₀ φ ψ : AuxStruct22 n → ℝ} (h_step_47092 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ aux_sym_3547 φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_step_2902 : ∀ y ∈ Ω, ∀ v, aux_sym_3547 φ₀ y v + 2 * aux_sym_1914 (fun j => aux_sym_310 (fun z => (ψ z : ℂ)) y (aux_decl_1015 j)) * aux_sym_1914 v ≤
      aux_sym_3547 φ y v)
    {C : Set (AuxStruct22 n)} (hC : IsCompact C) (h_step_9265 : C ⊆ Ω)
    {χ : AuxStruct22 n → ℝ} (hχ : auxDef_8083 Ω fun z => (χ z : ℂ)) (h_step_20672 : ∀ᶠ z in 𝓝ˢ C, χ z = 1)
    (α : AuxStruct22 n → AuxStruct22 n) (t : AuxStruct22 n → ℂ) (γ : Fin n → Fin n → AuxStruct22 n → ℂ)
    (hα : AEStronglyMeasurable α volume) (ht : AEStronglyMeasurable t volume)
    (hγ : ∀ j k, AEStronglyMeasurable (γ j k) volume)
    (h_step_28933 : ∀ y ∉ C, α y = 0) (h_step_43123 : ∀ y ∉ C, t y = 0) (h_step_5382 : ∀ y ∉ C, ∀ j k, γ j k y = 0)
    (h_step_8430 : ∫⁻ y, ENNReal.ofReal (aux_sym_1914 (α y)) < ⊤) (h_step_14728 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2) < ⊤)
    (h_step_4235 : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2) < ⊤)
    (hT : ∀ θ, auxDef_8083 Ω θ → ∫ y, (∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, auxDef_8083 Ω θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * aux_sym_1609 θ y (aux_decl_1015 j) - α y j * aux_sym_1609 θ y (aux_decl_1015 k))) :
    ∫⁻ y, ENNReal.ofReal (aux_sym_3547 φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
  classical
  obtain ⟨hχs, h_step_16723, h_step_20209⟩ := hχ
  have hsupp : Function.support (fun z => (χ z : ℂ)) = Function.support χ := by
    ext z; simp
  have h_step_40132 : ContDiff ℝ ∞ χ := by
    have := (Complex.reCLM.contDiff (n := ∞)).comp hχs
    simpa [Function.comp_def] using this
  have h_step_12697 : tsupport χ ⊆ Ω := by
    simpa [tsupport, hsupp] using h_step_20209
  set h_step_10656 : AuxStruct22 n → ℝ := fun y => φ y * χ y with hφt
  set h_step_42832 : AuxStruct22 n → ℝ := fun y => ψ y * χ y with h_step_1804
  have h_step_16053 : ContDiff ℝ ∞ h_step_10656 := aux_lem_19109 h_step_54887 hφ h_step_40132 h_step_12697
  have h_step_48860 : ContDiff ℝ ∞ h_step_42832 := aux_lem_19109 h_step_54887 hψ h_step_40132 h_step_12697
  have h_step_42809 : ∀ y, DifferentiableAt ℝ h_step_10656 y := fun y => (h_step_16053.differentiable (by simp)).differentiableAt
  have hdψ : ∀ y, DifferentiableAt ℝ h_step_42832 y := fun y => (h_step_48860.differentiable (by simp)).differentiableAt
  have hloc : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => h_step_20672.filter_mono (nhds_le_nhdsSet hy)
  have h_step_3547 : ∀ y ∈ C, h_step_10656 =ᶠ[𝓝 y] φ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hφt, hz]
  have h_step_17533 : ∀ y ∈ C, h_step_42832 =ᶠ[𝓝 y] ψ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [h_step_1804, hz]
  have h_step_5731 : ∀ y ∈ C, h_step_10656 y = φ y := fun y hy => (h_step_3547 y hy).eq_of_nhds
  have h_step_30256 : ∀ y ∈ C, h_step_42832 y = ψ y := fun y hy => (h_step_17533 y hy).eq_of_nhds
  set d : Fin n → AuxStruct22 n → ℂ := fun j y => complexDef_197 h_step_10656 y (aux_decl_1015 j) - complexDef_197 h_step_42832 y (aux_decl_1015 j) with hd
  have hdc : ∀ j, Continuous (d j) := fun j =>
    (continuous_lem_106 h_step_16053 (aux_decl_1015 j)).sub (continuous_lem_106 h_step_48860 (aux_decl_1015 j))
  set β : AuxStruct22 n → ℂ := fun y => ∑ j, α y j * d j y - t y * (Real.exp (h_step_42832 y) : ℂ) with hβ
  have aux_sym_4440 : ∀ f : AuxStruct22 n → ℝ, Continuous f → ∃ M, ∀ y ∈ C, |f y| ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩
  have h_step_5462 : ∀ j, AEStronglyMeasurable (fun y => α y j) volume := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have h_step_13455 : ∀ (v : AuxStruct22 n) j, ‖v j‖ ^ 2 ≤ aux_sym_1914 v := fun v j =>
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  have h_step_40844 : ∀ v : AuxStruct22 n, 0 ≤ aux_sym_1914 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have h_step_8534 : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    of_measurable_measure_lem_2 (h_step_5462 j) (lt_of_le_of_lt
      (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h_step_13455 (α y) j)) h_step_8430)
  have hmt : MemLp t 2 := of_measurable_measure_lem_2 ht h_step_14728
  have h_step_43761 : ∀ j k, MemLp (γ j k) 2 := fun j k => of_measurable_measure_lem_2 (hγ j k) (h_step_4235 j k)
  have h_step_55388 : Integrable fun y => aux_sym_1914 (α y) :=
    integrable_of_measurable_measure_lem_4 (continuous_lem_26.comp_aestronglyMeasurable hα) (fun y => h_step_40844 _) h_step_8430
  have h_step_55217 : Integrable fun y => ‖t y‖ ^ 2 :=
    integrable_of_measurable_measure_lem_4 (ht.norm.pow 2) (fun y => by positivity) h_step_14728
  have h_step_28546 : ∀ j k, Integrable fun y => ‖γ j k y‖ ^ 2 := fun j k =>
    integrable_of_measurable_measure_lem_4 ((hγ j k).norm.pow 2) (fun y => by positivity) (h_step_4235 j k)
  obtain ⟨aux_sym_6412, h_step_33150⟩ := aux_sym_4440 (fun y => ∑ j, ‖d j y‖) (continuous_finsetSum _ fun j _ => (hdc j).norm)
  obtain ⟨h_step_39820, h_step_14710⟩ := aux_sym_4440 (fun y => Real.exp (h_step_42832 y)) (Real.continuous_exp.comp h_step_48860.continuous)
  set M' : ℝ := max (max aux_sym_6412 h_step_39820) 0 with hM'
  have h_step_27026 : ∀ y, ‖β y‖ ≤ M' * (∑ j, ‖α y j‖ + ‖t y‖) := by
    intro y
    by_cases hy : y ∈ C
    · have h1 : ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (h_step_42832 y) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq (by simp))) ?_)
        simp [abs_of_pos (Real.exp_pos _)]
      have hd' : ∀ j, ‖d j y‖ ≤ M' := fun j => by
        have := h_step_33150 y hy
        have h2 : ‖d j y‖ ≤ ∑ i, ‖d i y‖ :=
          Finset.single_le_sum (f := fun i => ‖d i y‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        have h3 : ∑ i, ‖d i y‖ ≤ |∑ i, ‖d i y‖| := le_abs_self _
        have : aux_sym_6412 ≤ M' := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have aux_sym_7719 : Real.exp (h_step_42832 y) ≤ M' := by
        have := h_step_14710 y hy
        rw [abs_of_pos (Real.exp_pos _)] at this
        exact this.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      calc ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (h_step_42832 y) := h1
        _ ≤ ∑ j, ‖α y j‖ * M' + ‖t y‖ * M' := by
          gcongr with j
          exact hd' j
        _ = M' * (∑ j, ‖α y j‖ + ‖t y‖) := by rw [← Finset.sum_mul]; ring
    · have : β y = 0 := by simp [hβ, h_step_28933 y hy, h_step_43123 y hy]
      rw [this, norm_zero]
      have : 0 ≤ M' := le_max_right _ _
      positivity
  have h_step_6429 : AEStronglyMeasurable β volume := by
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun j y => α y j * d j y) _ fun j _ => ?_).sub ?_
    · exact (h_step_5462 j).mul (hdc j).aestronglyMeasurable
    · exact ht.mul (continuous_ofReal.comp (Real.continuous_exp.comp h_step_48860.continuous)).aestronglyMeasurable
  have h_step_14885 : MemLp β 2 := by
    have hg : MemLp (fun y => M' * (∑ j, ‖α y j‖ + ‖t y‖)) 2 :=
      ((memLp_finsetSum _ fun j _ => (h_step_8534 j).norm).add hmt.norm).const_mul M'
    refine hg.of_le h_step_6429 (Eventually.of_forall fun y => (h_step_27026 y).trans (le_of_eq ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ M' := le_max_right _ _
    positivity
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ C := fun y hy h_step_32025 => by
    have := hR h_step_32025
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hE : ContDiff ℝ ∞ fun y => (Real.exp (h_step_10656 y - h_step_42832 y) : ℂ) := by
    have := ofRealCLM.contDiff.comp ((h_step_16053.sub h_step_48860).exp)
    simpa [Function.comp_def] using this
  have h_step_29406 : ∀ θ, auxDef_8083 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j) := by
    intro θ hθ
    obtain ⟨hθs, h_step_5732, -⟩ := hθ
    set ϑ : AuxStruct22 n → ℂ := fun y => (χ y : ℂ) * (θ y * (Real.exp (h_step_10656 y - h_step_42832 y) : ℂ)) with aux_sym_4395
    have h_step_26454 : auxDef_8083 Ω ϑ :=
      ⟨hχs.mul (hθs.mul hE), h_step_16723.mul_right, (tsupport_mul_subset_left).trans h_step_20209⟩
    have aux_sym_918 : ∀ y, (∑ j, α y j * aux_sym_310 ϑ y (aux_decl_1015 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j) + θ y * ∑ j, α y j * d j y := by
      intro y
      by_cases hy : y ∈ C
      · have aux_sym_398 : ϑ =ᶠ[𝓝 y] fun z => θ z * (Real.exp (h_step_10656 z - h_step_42832 z) : ℂ) := by
          filter_upwards [hloc y hy] with z hz
          simp [aux_sym_4395, hz]
        have h_step_44774 : DifferentiableAt ℝ θ y := (hθs.differentiable (by simp)).differentiableAt
        have h_step_24047 : DifferentiableAt ℝ (fun z => (Real.exp (h_step_10656 z - h_step_42832 z) : ℂ)) y :=
          (hE.differentiable (by simp)).differentiableAt
        have h_step_25383 : ∀ j, aux_sym_310 ϑ y (aux_decl_1015 j) = aux_sym_310 θ y (aux_decl_1015 j) * (Real.exp (h_step_10656 y - h_step_42832 y) : ℂ) +
            θ y * ((Real.exp (h_step_10656 y - h_step_42832 y) : ℂ) * d j y) := by
          intro j
          rw [eq_of_nhds_lem_11 aux_sym_398, aux_sym_754 h_step_44774 h_step_24047,
            complex_exp_eq_of_deriv_lem_2 (u := fun z => h_step_10656 z - h_step_42832 z) ((h_step_42809 y).sub (hdψ y)), eq_of_deriv_lem (h_step_42809 y) (hdψ y)]
        have h_step_42209 : (Real.exp (h_step_10656 y - h_step_42832 y) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add, h_step_5731 y hy, h_step_30256 y hy]
          simp
        simp only [h_step_25383, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (α y j * aux_sym_310 θ y (aux_decl_1015 j) + θ y * (α y j * d j y)) * h_step_42209
      · simp [h_step_28933 y hy]
    have aux_sym_3199 : ∀ y, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = t y * θ y * (Real.exp (h_step_42832 y) : ℂ) := by
      intro y
      by_cases hy : y ∈ C
      · have h1 : χ y = 1 := (hloc y hy).self_of_nhds
        have h2 : (Real.exp (h_step_10656 y - h_step_42832 y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
            (Real.exp (h_step_42832 y) : ℂ) := by
          rw [← ofReal_mul, ← Real.exp_add, h_step_5731 y hy, h_step_30256 y hy]
          congr 2
          ring
        simp only [aux_sym_4395, h1, ofReal_one, one_mul]
        linear_combination (t y * θ y) * h2
      · simp [h_step_43123 y hy]
    have key : ∫ y, (∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j) + θ y * ∑ j, α y j * d j y) =
        ∫ y, t y * θ y * (Real.exp (h_step_42832 y) : ℂ) := by
      have := hT ϑ h_step_26454
      rwa [integral_congr_ae (Eventually.of_forall aux_sym_918), integral_congr_ae (Eventually.of_forall aux_sym_3199)] at this
    have aux_sym_8671 : Integrable fun y => ∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j) :=
      integrable_finsetSum _ fun j _ =>
        integrable_of_complex_continuous_lem_6 (h_step_8534 j) (continuous_of_complex_lem_21 hθs _) (of_complex_lem_395 h_step_5732 _)
    have aux_sym_10340 : Integrable fun y => θ y * ∑ j, α y j * d j y := by
      have : (fun y => θ y * ∑ j, α y j * d j y) = fun y => ∑ j, α y j * (θ y * d j y) := by
        funext y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun j _ =>
        integrable_of_complex_continuous_lem_6 (h_step_8534 j) (hθs.continuous.mul (hdc j)) h_step_5732.mul_right
    have aux_sym_7506 : Integrable fun y => t y * θ y * (Real.exp (h_step_42832 y) : ℂ) := by
      have : (fun y => t y * θ y * (Real.exp (h_step_42832 y) : ℂ)) =
          fun y => t y * (θ y * (Real.exp (h_step_42832 y) : ℂ)) := by
        funext y; ring
      rw [this]
      exact integrable_of_complex_continuous_lem_6 hmt
        (hθs.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp h_step_48860.continuous)))
        h_step_5732.mul_right
    have h_step_22557 : (fun y => β y * θ y) =
        fun y => θ y * ∑ j, α y j * d j y - t y * θ y * (Real.exp (h_step_42832 y) : ℂ) := by
      funext y
      simp only [hβ]
      ring
    rw [h_step_22557, integral_sub aux_sym_10340 aux_sym_7506, ← key, integral_add aux_sym_8671 aux_sym_10340]
    ring
  have h_step_43030 : ∀ θ, auxDef_8083 univ θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * aux_sym_1609 θ y (aux_decl_1015 j) - α y j * aux_sym_1609 θ y (aux_decl_1015 k)) := by
    intro θ hθ j k
    obtain ⟨hθs, h_step_5732, -⟩ := hθ
    set ϑ : AuxStruct22 n → ℂ := fun y => (χ y : ℂ) * θ y with aux_sym_4395
    have h_step_26454 : auxDef_8083 Ω ϑ := ⟨hχs.mul hθs, h_step_16723.mul_right, (tsupport_mul_subset_left).trans h_step_20209⟩
    have aux_sym_4884 : ∀ y, γ j k y * ϑ y = γ j k y * θ y := by
      intro y
      by_cases hy : y ∈ C
      · simp [aux_sym_4395, (hloc y hy).self_of_nhds]
      · simp [h_step_5382 y hy]
    have aux_sym_6486 : ∀ y, α y k * aux_sym_1609 ϑ y (aux_decl_1015 j) - α y j * aux_sym_1609 ϑ y (aux_decl_1015 k) =
        α y k * aux_sym_1609 θ y (aux_decl_1015 j) - α y j * aux_sym_1609 θ y (aux_decl_1015 k) := by
      intro y
      by_cases hy : y ∈ C
      · have aux_sym_398 : ϑ =ᶠ[𝓝 y] θ := by
          filter_upwards [hloc y hy] with z hz
          simp [aux_sym_4395, hz]
        rw [eq_of_complex_nhds_lem_6 aux_sym_398, eq_of_complex_nhds_lem_6 aux_sym_398]
      · simp [h_step_28933 y hy]
    have := hS ϑ h_step_26454 j k
    rwa [integral_congr_ae (Eventually.of_forall aux_sym_4884), integral_congr_ae (Eventually.of_forall aux_sym_6486)] at this
  have h_step_25124 := hW n h_step_10656 (fun j y => α y j) β γ R h_step_16053 h_step_8534 h_step_14885 h_step_43761
    (fun y hy => ⟨by simp [hβ, h_step_28933 y (hout y hy), h_step_43123 y (hout y hy)],
      fun j => ⟨by simp [h_step_28933 y (hout y hy)], fun k => h_step_5382 y (hout y hy) j k⟩⟩)
    (fun θ hθ => ⟨h_step_29406 θ hθ, h_step_43030 θ hθ⟩)
  set e : AuxStruct22 n → ℝ := fun y => Real.exp (-h_step_10656 y) with he
  have aux_sym_7728 : Continuous e := Real.continuous_exp.comp h_step_16053.continuous.neg
  set aux_sym_4940 : AuxStruct22 n → ℝ := fun y => 2 * aux_sym_1914 (fun j => complexDef_197 h_step_42832 y (aux_decl_1015 j)) * e y with hFa
  have h_step_49158 : Continuous aux_sym_4940 :=
    (continuous_const.mul (continuous_lem_26.comp (continuous_pi fun j => continuous_lem_106 h_step_48860 (aux_decl_1015 j)))).mul aux_sym_7728
  set aux_sym_9622 : AuxStruct22 n → ℝ := fun y => Real.exp (-(h_step_10656 y - 2 * h_step_42832 y)) with h_step_14620
  have h_step_45834 : Continuous aux_sym_9622 :=
    Real.continuous_exp.comp ((h_step_16053.continuous.sub (continuous_const.mul h_step_48860.continuous)).neg)
  set S : AuxStruct22 n → ℝ := fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 with hS'
  have hS0 : ∀ y, 0 ≤ S y := fun y => by positivity
  have hIS : Integrable S :=
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => h_step_28546 j k).div_const 2
  have h_step_15867 : ∀ (F g : AuxStruct22 n → ℝ), Continuous F → Integrable g → (∀ y, 0 ≤ g y) →
      (∀ y ∉ C, g y = 0) → Integrable fun y => F y * g y := by
    intro F g hF hg hg0 h_step_46364
    obtain ⟨M, hM⟩ := aux_sym_4440 F hF
    refine Integrable.mono' (hg.const_mul M) (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
      exact mul_le_mul_of_nonneg_right (hM y hy) (hg0 y)
    · simp [h_step_46364 y hy]
  have h_step_56016 : ∀ y ∉ C, aux_sym_1914 (α y) = 0 := fun y hy => by simp [h_step_28933 y hy, aux_sym_1914]
  have aux_sym_10424 : Integrable fun y => aux_sym_4940 y * aux_sym_1914 (α y) :=
    h_step_15867 aux_sym_4940 _ h_step_49158 h_step_55388 (fun y => h_step_40844 _) h_step_56016
  have h_step_30809 : Integrable fun y => aux_sym_9622 y * ‖t y‖ ^ 2 :=
    h_step_15867 aux_sym_9622 _ h_step_45834 h_step_55217 (fun y => by positivity) (fun y hy => by simp [h_step_43123 y hy])
  have aux_sym_10610 : Integrable fun y => e y * S y :=
    h_step_15867 e S aux_sym_7728 hIS hS0 (fun y hy => by simp [hS', h_step_5382 y hy])
  have aux_sym_8433 : Continuous (fderiv ℝ (fderiv ℝ h_step_10656)) :=
    (h_step_16053.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      (by simp)
  have h_step_30288 : Integrable fun y => aux_sym_3547 h_step_10656 y (α y) * e y := by
    have hb := h_step_15867 (fun y => ‖fderiv ℝ (fderiv ℝ h_step_10656) y‖ * e y / 2) _ ((aux_sym_8433.norm.mul aux_sym_7728).div_const 2)
      h_step_55388 (fun y => h_step_40844 _) h_step_56016
    refine Integrable.mono' hb (((continuous_lem_129 h_step_16053).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hα)).mul aux_sym_7728.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := deriv_norm_le_lem_9 h_step_10656 y (α y)
    have he0 : 0 < e y := Real.exp_pos _
    calc |aux_sym_3547 h_step_10656 y (α y)| * e y ≤ ‖fderiv ℝ (fderiv ℝ h_step_10656) y‖ * aux_sym_1914 (α y) / 2 * e y := by gcongr
      _ = ‖fderiv ℝ (fderiv ℝ h_step_10656) y‖ * e y / 2 * aux_sym_1914 (α y) := by ring
  have aux_sym_4884 : ∀ y, (‖β y - ∑ j, aux_sym_310 (fun z => (h_step_10656 z : ℂ)) y (aux_decl_1015 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_step_10656 y) ≤
      aux_sym_4940 y * aux_sym_1914 (α y) + 2 * (aux_sym_9622 y * ‖t y‖ ^ 2) + e y * S y := by
    intro y
    by_cases hy : y ∈ C
    · have h_step_52198 : ∀ j, aux_sym_310 (fun z => (h_step_10656 z : ℂ)) y (aux_decl_1015 j) = complexDef_197 h_step_10656 y (aux_decl_1015 j) := fun j =>
        complex_eq_of_deriv_lem_2 (h_step_42809 y) _
      set a : ℂ := ∑ j, α y j * complexDef_197 h_step_42832 y (aux_decl_1015 j) with ha
      set b : ℂ := t y * (Real.exp (h_step_42832 y) : ℂ) with hb
      have hx : β y - ∑ j, aux_sym_310 (fun z => (h_step_10656 z : ℂ)) y (aux_decl_1015 j) * α y j = -(a + b) := by
        have h1 : ∑ j, complexDef_197 h_step_10656 y (aux_decl_1015 j) * α y j = ∑ j, α y j * complexDef_197 h_step_10656 y (aux_decl_1015 j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [hβ, hd, h_step_52198, h1, ha, hb, mul_sub, Finset.sum_sub_distrib]
        ring
      have hna : ‖a‖ ^ 2 ≤ aux_sym_1914 (α y) * aux_sym_1914 (fun j => complexDef_197 h_step_42832 y (aux_decl_1015 j)) :=
        norm_sum_le_lem_9 (α y) (fun j => complexDef_197 h_step_42832 y (aux_decl_1015 j))
      have hnb : ‖b‖ = ‖t y‖ * Real.exp (h_step_42832 y) := by
        rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hab : ‖-(a + b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        rw [norm_neg]
        have := norm_add_le a b
        have h0 : 0 ≤ ‖a + b‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
      have h_step_18516 : aux_sym_9622 y = Real.exp (h_step_42832 y) ^ 2 * e y := by
        simp only [h_step_14620, he, sq, ← Real.exp_add]
        congr 1
        ring
      have he0 : 0 ≤ e y := (Real.exp_pos _).le
      rw [hx, h_step_18516]
      have key : ‖-(a + b)‖ ^ 2 ≤ 2 * (aux_sym_1914 (α y) * aux_sym_1914 (fun j => complexDef_197 h_step_42832 y (aux_decl_1015 j))) +
          2 * (‖t y‖ ^ 2 * Real.exp (h_step_42832 y) ^ 2) := by
        have : ‖b‖ ^ 2 = ‖t y‖ ^ 2 * Real.exp (h_step_42832 y) ^ 2 := by rw [hnb]; ring
        linarith
      have : (‖-(a + b)‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_step_10656 y) =
          ‖-(a + b)‖ ^ 2 * e y + e y * S y := by
        simp only [he, hS']
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_right key he0
      simp only [hFa]
      nlinarith
    · have h_step_45916 : β y = 0 := by simp [hβ, h_step_28933 y hy, h_step_43123 y hy]
      simp [h_step_45916, h_step_28933 y hy, h_step_43123 y hy, aux_sym_1914, hS', he, h_step_5382 y hy]
  have aux_sym_6486 : ∀ y, aux_sym_3547 φ₀ y (α y) * Real.exp (-φ y) + aux_sym_4940 y * aux_sym_1914 (α y) ≤ aux_sym_3547 h_step_10656 y (α y) * e y ∧
      0 ≤ aux_sym_3547 φ₀ y (α y) * Real.exp (-φ y) := by
    intro y
    by_cases hy : y ∈ C
    · have hl : aux_sym_3547 h_step_10656 y (α y) = aux_sym_3547 φ y (α y) := eq_of_nhds_lem_4 (h_step_3547 y hy) _
      have hr : (fun j => complexDef_197 h_step_42832 y (aux_decl_1015 j)) = fun j => aux_sym_310 (fun z => (ψ z : ℂ)) y (aux_decl_1015 j) := by
        funext j
        rw [← complex_eq_of_deriv_lem_2 (hdψ y)]
        exact eq_of_nhds_lem_11 (by filter_upwards [h_step_17533 y hy] with z hz; simp [hz]) _
      have h1 := h_step_2902 y (h_step_9265 hy) (α y)
      have hE : 0 < Real.exp (-φ y) := Real.exp_pos _
      refine ⟨?_, mul_nonneg (hφ₀ y (h_step_9265 hy) _) hE.le⟩
      simp only [hFa, he, hl, h_step_5731 y hy, hr]
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    · rw [h_step_28933 y hy]
      simp [aux_eq_zero_lem_1382, aux_sym_1914]
  have hW' : ∫ y, aux_sym_3547 h_step_10656 y (α y) * e y ≤ ∫ y, (‖β y - ∑ j, aux_sym_310 (fun z => (h_step_10656 z : ℂ)) y (aux_decl_1015 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_step_10656 y) := h_step_25124
  have IR : Integrable fun y => aux_sym_4940 y * aux_sym_1914 (α y) + 2 * (aux_sym_9622 y * ‖t y‖ ^ 2) + e y * S y :=
    (aux_sym_10424.add (h_step_30809.const_mul 2)).add aux_sym_10610
  have h2 : ∫ y, (‖β y - ∑ j, aux_sym_310 (fun z => (h_step_10656 z : ℂ)) y (aux_decl_1015 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-h_step_10656 y) ≤
      ∫ y, (aux_sym_4940 y * aux_sym_1914 (α y) + 2 * (aux_sym_9622 y * ‖t y‖ ^ 2) + e y * S y) :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) IR (Eventually.of_forall aux_sym_4884)
  have h3 : ∫ y, (aux_sym_3547 h_step_10656 y (α y) * e y - aux_sym_4940 y * aux_sym_1914 (α y)) ≤
      2 * (∫ y, aux_sym_9622 y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
    rw [integral_sub h_step_30288 aux_sym_10424]
    have h_step_29844 : Integrable fun y => aux_sym_4940 y * aux_sym_1914 (α y) + 2 * (aux_sym_9622 y * ‖t y‖ ^ 2) := aux_sym_10424.add (h_step_30809.const_mul 2)
    have h_step_45860 : Integrable fun y => 2 * (aux_sym_9622 y * ‖t y‖ ^ 2) := h_step_30809.const_mul 2
    have aux_sym_2347 : ∫ y, (aux_sym_4940 y * aux_sym_1914 (α y) + 2 * (aux_sym_9622 y * ‖t y‖ ^ 2) + e y * S y) =
        (∫ y, aux_sym_4940 y * aux_sym_1914 (α y)) + 2 * (∫ y, aux_sym_9622 y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
      rw [integral_add h_step_29844 aux_sym_10610, integral_add aux_sym_10424 h_step_45860, integral_const_mul]
    have := hW'.trans (h2.trans aux_sym_2347.le)
    linarith
  have h_step_25519 : ∀ y, 0 ≤ aux_sym_3547 h_step_10656 y (α y) * e y - aux_sym_4940 y * aux_sym_1914 (α y) := fun y => by
    linarith [(aux_sym_6486 y).1, (aux_sym_6486 y).2]
  have h_step_54640 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) =
      ENNReal.ofReal (∫ y, aux_sym_9622 y * ‖t y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_step_30809 (Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · simp only [h_step_14620, h_step_5731 y hy, h_step_30256 y hy]
      ring_nf
    · simp [h_step_43123 y hy]
  have h_step_25590 : (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 =
      ENNReal.ofReal (∫ y, e y * S y) := by
    rw [ofReal_integral_eq_lintegral_ofReal aux_sym_10610 (Eventually.of_forall fun y => by positivity)]
    have hm : ∀ j k, AEMeasurable (fun y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) volume := fun j k =>
      (((hγ j k).norm.pow 2).mul aux_sym_7728.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hc : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y) := fun j k => lintegral_congr fun y => by
      by_cases hy : y ∈ C
      · simp only [he, h_step_5731 y hy]
      · simp [h_step_5382 y hy j k]
    simp_rw [hc]
    have aux_sym_2202 : ∀ y, ENNReal.ofReal (e y * S y) =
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
    rw [lintegral_congr aux_sym_2202, lintegral_mul_const' _ _ (by simp), div_eq_mul_inv,
      lintegral_finsetSum' (f := fun j y => ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _
        fun j _ => Finset.aemeasurable_fun_sum _ fun k _ => hm j k]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_finsetSum' (f := fun k y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _ fun k _ => hm j k).symm
  have h_step_30236 : 0 ≤ ∫ y, aux_sym_9622 y * ‖t y‖ ^ 2 := integral_nonneg fun y => by positivity
  have h_step_49339 : 0 ≤ ∫ y, e y * S y := integral_nonneg fun y => by positivity
  calc ∫⁻ y, ENNReal.ofReal (aux_sym_3547 φ₀ y (α y) * Real.exp (-φ y))
      ≤ ∫⁻ y, ENNReal.ofReal (aux_sym_3547 h_step_10656 y (α y) * e y - aux_sym_4940 y * aux_sym_1914 (α y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by linarith [(aux_sym_6486 y).1])
    _ = ENNReal.ofReal (∫ y, (aux_sym_3547 h_step_10656 y (α y) * e y - aux_sym_4940 y * aux_sym_1914 (α y))) :=
        (ofReal_integral_eq_lintegral_ofReal (h_step_30288.sub aux_sym_10424) (Eventually.of_forall h_step_25519)).symm
    _ ≤ ENNReal.ofReal (2 * (∫ y, aux_sym_9622 y * ‖t y‖ ^ 2) + ∫ y, e y * S y) := ENNReal.ofReal_le_ofReal h3
    _ = 2 * ENNReal.ofReal (∫ y, aux_sym_9622 y * ‖t y‖ ^ 2) + ENNReal.ofReal (∫ y, e y * S y) := by
        rw [ENNReal.ofReal_add (by positivity) h_step_49339, ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = _ := by rw [h_step_54640, h_step_25590]

end aux_sym_5167.AuxNs5459.MeasurableMeasureNs108
