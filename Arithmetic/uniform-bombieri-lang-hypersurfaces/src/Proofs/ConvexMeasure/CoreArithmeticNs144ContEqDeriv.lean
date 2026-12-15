import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1554

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4)

variable {n : ℕ}

lemma cont_eq_of_deriv_lem_2 (g : Space2 n → ℂ) (hg : Continuous (fderiv ℝ g)) :
    Continuous (fun p : Space2 n × Space2 n => derivDef_8 g p.1 p.2) := by
  unfold derivDef_8; fun_prop

lemma cont_eq_of_deriv_lem (f : Space2 n → ℝ) (hf : Continuous (fderiv ℝ (fderiv ℝ f))) :
    Continuous (fun p : Space2 n × Space2 n => derivDef_60 f p.1 p.2) := by
  unfold derivDef_60; fun_prop

lemma measurable_eq_of_cont_lem_4 {E : Type} [TopologicalSpace E] (F : Space2 n → Space2 n → E)
    (hF : Continuous (fun p : Space2 n × Space2 n => F p.1 p.2)) {a : Space2 n → Space2 n}
    (ha : AEStronglyMeasurable a volume) : AEStronglyMeasurable (fun y => F y (a y)) volume :=
  hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha)

lemma convex_measure_eq_lem_5906 (f : Space2 n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma cont_deriv_prop_lem (f : Space2 n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (contDiff_infty_iff_fderiv.1 hf).2.continuous_fderiv (by simp)

lemma deriv_norm_le_lem_6 (g : Space2 n → ℂ) (y v : Space2 n) : ‖derivDef_8 g y v‖ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := by
  unfold derivDef_8
  have h1 := (fderiv ℝ g y).le_opNorm v
  have h2 := (fderiv ℝ g y).le_opNorm (Complex.I • v)
  have h3 : ‖(Complex.I • v : Space2 n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h4 := norm_sub_le (fderiv ℝ g y v) (Complex.I * fderiv ℝ g y (Complex.I • v))
  rw [norm_mul, Complex.norm_I, one_mul] at h4
  rw [h3] at h2
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h5, div_le_iff₀ (by norm_num)]
  linarith

lemma integrable_prop_of_measurable_lem_2 {E : Type} [NormedAddCommGroup E] {R C : ℝ} (Q : Space2 n → ℝ)
    (hQ : Integrable Q) (g : Space2 n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (core_arithmetic_prop_lem_2620 : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * (1 + Q y)) :
    Integrable g := by
  have hI : Integrable ((closedBall (0 : Space2 n) R).indicator (fun y => C * (1 + Q y))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact Integrable.const_mul
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).add hQ.integrableOn) C
  refine hI.mono' hg (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · rw [indicator_of_mem (by simpa using hy)]
    exact core_arithmetic_prop_lem_2620 y hy
  · rw [hout y (lt_of_not_ge hy)]
    simp [indicator, hy]

lemma convex_measure_prop_of_measurable_norm_lem_2 {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {R C : ℝ}
    (h : Space2 n → F) (hh : MemLp h 2) (g : Space2 n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (core_arithmetic_prop_lem_2620 : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * ‖h y‖) :
    MemLp g 2 := by
  refine (hh.norm.const_smul |C|).of_le hg (Eventually.of_forall fun y => ?_)
  have hC : C * ‖h y‖ ≤ |C| * ‖h y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs, abs_norm]
  by_cases hy : ‖y‖ ≤ R
  · exact (core_arithmetic_prop_lem_2620 y hy).trans hC
  · rw [hout y (lt_of_not_ge hy), norm_zero]; positivity

lemma norm_exists_of_cont_lem {E : Type} [NormedAddCommGroup E] (R : ℝ) (f : Space2 n → E) (hf : Continuous f) :
    ∃ c, 0 ≤ c ∧ ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : Space2 n) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun y hy => (hc y (by simpa using hy)).trans (le_max_left _ _)⟩

lemma mvpoly_poly_exists_of_ideal_prime_lem (T E L M P Q Γ : ℝ) (B r : ℂ) (hs : T + E ≠ 0) (hPQ : P * Q = 1) (hΓ : T * Γ = 0) :
    (L - ((T + E)⁻¹ * M + -((T + E) ^ 2)⁻¹ * ‖r‖ ^ 2)) * ((T + E) * P) -
      (‖(Q : ℂ) * B + ((T + E)⁻¹ : ℝ) * r‖ ^ 2 + Γ / 2) * ((T + E) * P) =
    ((T * L - M) * P - T * ‖B‖ ^ 2 * Q - 2 * (B * conj r).re) +
      E * (L * P - ‖B‖ ^ 2 * Q - Γ / 2 * P) := by
  set s := T + E with h_step_hyp_2560
  set u := s⁻¹ with h_step_hyp_42056
  have hu : u * s = 1 := inv_mul_cancel₀ hs
  have hu2 : (s ^ 2)⁻¹ = u ^ 2 := by rw [h_step_hyp_42056, inv_pow]
  rw [hu2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (-M * P - 2 * (B.re * r.re + B.im * r.im) * Q * P) * hu +
    (-s * (B.re * B.re + B.im * B.im) * Q - 2 * (B.re * r.re + B.im * r.im)) * hPQ +
    (-P / 2) * hΓ

end ConvexMeasureNs1554

namespace ConvexMeasureNs1554

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4)

variable {n : ℕ}

lemma convex_measure_eq_zero_lem_952 (g : Space2 n → ℂ) (y : Space2 n) : derivDef_8 g y 0 = 0 := by simp [derivDef_8]

lemma cont_eq_zero_lem_6 (f : Space2 n → ℝ) (y : Space2 n) : derivDef_60 f y 0 = 0 := by simp [derivDef_60]

lemma deriv_log_le_lem (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma deriv_log_eq_lem (ε : ℝ) : deriv (fun t => Real.log (t + ε)) = fun t => (t + ε)⁻¹ :=
  funext fun t => by rw [deriv_comp_add_const Real.log ε t, Real.deriv_log]

lemma deriv_eq_lem_882 (ε t : ℝ) : deriv (fun t => (t + ε)⁻¹) t = -((t + ε) ^ 2)⁻¹ := by
  have h := deriv_comp_add_const (fun x : ℝ => x⁻¹) ε t
  beta_reduce at h
  rw [h, deriv_inv]

lemma log_norm_eq_lem_12 (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (φ τ : Space2 n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : Space2 n) :
    derivDef_60 (fun z => φ z - Real.log (τ z + ε)) y v =
      derivDef_60 φ y v - ((τ y + ε)⁻¹ * derivDef_60 τ y v + -((τ y + ε) ^ 2)⁻¹ * ‖diffDerivDef τ y v‖ ^ 2) := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have h1 := (matrix_linear_eq_lem_7804.second.prop_fld_200 n φ (fun z => Real.log (τ z + ε)) 0 y v
    (hφ.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))).2.1
  rw [h1]
  congr 1
  have hl : ContDiffAt ℝ 2 Real.log (τ y + ε) := Real.contDiffAt_log.2 (hpos y).ne'
  have hχ : ContDiffAt ℝ 2 (fun t => Real.log (t + ε)) (τ y) :=
    hl.comp (τ y) (contDiffAt_id.add contDiffAt_const)
  have h2 := matrix_linear_eq_lem_7804.derivDef_60.2.2.1 (Space2 n) (fun t => Real.log (t + ε)) τ y v
    (hτ.contDiffAt.of_le (by simp)) hχ
  rw [deriv_log_eq_lem, deriv_eq_lem_882] at h2
  exact h2

lemma log_eq_lem_168 (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (φ τ : Space2 n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : Space2 n) :
    derivDef_8 (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      diffDerivDef φ y v - (((τ y + ε)⁻¹ : ℝ) : ℂ) * diffDerivDef τ y v := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have e : (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) =
      fun z => (φ z : ℂ) - (Real.log (τ z + ε) : ℂ) := funext fun z => by push_cast; ring
  rw [e, (matrix_linear_eq_lem_7804.first.ring n _ _ y v ((convex_measure_eq_lem_5906 φ hφ).differentiable (by simp) y)
    ((convex_measure_eq_lem_5906 _ hg).differentiable (by simp) y)).2.2.1]
  have h3 := matrix_linear_eq_lem_7804.first.real n (fun t => Real.log (t + ε)) τ y v (hτ.differentiable (by simp) y)
    ((differentiableAt_id.add_const ε).log (hpos y).ne')
  rw [deriv_log_eq_lem] at h3
  have h_eq_hyp_9622 : derivDef_8 (fun z => ((Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      (((τ y + ε)⁻¹ : ℝ) : ℂ) * diffDerivDef τ y v := h3
  rw [h_eq_hyp_9622]
  rfl

lemma exp_sum_eq_of_norm_lem (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) (φ : Space2 n → ℝ) (α : Space2 n → Space2 n) (b θ : Space2 n → ℂ)
    (R : ℝ) (hφ : ContDiff ℝ ∞ φ) (hα : MemLp α 2) (hb : MemLp b 2)
    (hR : ∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0)
    (log_height_le_lem_26 : IsSumIntegralEqPred univ (fun y => Real.exp (-φ y) • α y) b) (hθ : IsSuppSubsetPred4 univ θ) :
    ∫ y, ((Real.exp (φ y) : ℂ) * b y + diffDerivDef φ y (α y)) * θ y =
      -∫ y, ∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j) := by
  have hE : ContDiff ℝ ∞ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) :=
    convex_measure_eq_lem_5906 _ (Real.contDiff_exp.comp hφ)
  have h_exp_eq_hyp_10 := matrix_linear_eq_lem_7804.second.parts n univ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) θ 0 isOpen_univ
    hE.contDiffOn hθ
  have h_eq_hyp_7786 : ContDiff ℝ ∞ θ := hθ.1
  have h1 := log_height_le_lem_26 _ h_exp_eq_hyp_10.1
  rw [Measure.restrict_univ] at h1
  beta_reduce at h1
  have h_step_hyp_10212 : ∀ y v, derivDef_8 θ y v = ∑ j, v j * derivDef_8 θ y (convexMeasureDef_898 j) :=
    fun y v => (matrix_linear_eq_lem_7804.first.coords n θ y v).1
  have matrix_linear_exists_lem_288 : ∀ y, ∑ j, (Real.exp (-φ y) • α y) j *
      derivDef_8 (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y (convexMeasureDef_898 j) =
      ∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j) + θ y * diffDerivDef φ y (α y) := by
    intro y
    have hm : ∀ v, derivDef_8 (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y v =
        (Real.exp (φ y) : ℂ) * derivDef_8 θ y v + derivDef_8 (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v * θ y :=
      fun v => (matrix_linear_eq_lem_7804.first.ring n _ θ y v (hE.differentiable (by simp) y)
        (h_eq_hyp_7786.differentiable (by simp) y)).2.2.2.2.1
    have hr : ∀ v, derivDef_8 (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v =
        (Real.exp (φ y) : ℂ) * diffDerivDef φ y v := fun v => by
      have := matrix_linear_eq_lem_7804.first.real n Real.exp φ y v (hφ.differentiable (by simp) y)
        Real.differentiableAt_exp
      rw [Real.deriv_exp] at this
      exact this
    have hc : diffDerivDef φ y (α y) = ∑ j, α y j * diffDerivDef φ y (convexMeasureDef_898 j) :=
      (matrix_linear_eq_lem_7804.first.coords n (fun z => (φ z : ℂ)) y (α y)).1
    have matrix_linear_eq_lem_5150 : ((Real.exp (-φ y) : ℝ) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    simp only [hm, hr, Pi.smul_apply, Complex.real_smul]
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (α y j * derivDef_8 θ y (convexMeasureDef_898 j) +
      α y j * diffDerivDef φ y (convexMeasureDef_898 j) * θ y) * matrix_linear_eq_lem_5150
  have hS : ∀ y, ∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j) = derivDef_8 θ y (α y) := fun y => (h_step_hyp_10212 y _).symm
  set Q : Space2 n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 with h_step_hyp_55996
  have hQ : Integrable Q := ((memLp_two_iff_integrable_sq_norm hα.aestronglyMeasurable).1 hα).add
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)
  have polynomial_rings_lt_lem_106 : ∀ y, ‖α y‖ ≤ 1 + Q y := fun y => by
    have := deriv_log_le_lem ‖α y‖; have := sq_nonneg ‖b y‖; simp only [h_step_hyp_55996]; linarith
  have hb1 : ∀ y, ‖b y‖ ≤ 1 + Q y := fun y => by
    have := deriv_log_le_lem ‖b y‖; have := sq_nonneg ‖α y‖; simp only [h_step_hyp_55996]; linarith
  have h_cont_hyp_72 : Continuous (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) := h_exp_eq_hyp_10.1.1.continuous
  obtain ⟨linear_recurrence_eq_lem_486, schemes_curves_mem_lem_272, h_le_hyp_3308⟩ := norm_exists_of_cont_lem R _ h_cont_hyp_72
  obtain ⟨linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_1694, h_le_hyp_6212⟩ := norm_exists_of_cont_lem R _ h_eq_hyp_7786.continuous
  obtain ⟨linear_recurrence_eq_lem_320, prop_fld_1940, h_le_hyp_7428⟩ := norm_exists_of_cont_lem R _ (hφ.continuous_fderiv (by simp))
  obtain ⟨linear_recurrence_eq_lem_844, h_le_hyp_14932, h_step_hyp_39788⟩ := norm_exists_of_cont_lem R _ (h_eq_hyp_7786.continuous_fderiv (by simp))
  have hI1 : Integrable (fun y => b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y)) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := linear_recurrence_eq_lem_486) Q hQ _
      (hb.aestronglyMeasurable.mul h_cont_hyp_72.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2]) (fun y hy => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (h_le_hyp_3308 y hy) (hb1 y) (norm_nonneg _) schemes_curves_mem_lem_272
  have h_step_hyp_31202 : Continuous (fun p : Space2 n × Space2 n => diffDerivDef φ p.1 p.2) :=
    cont_eq_of_deriv_lem_2 _ ((convex_measure_eq_lem_5906 φ hφ).continuous_fderiv (by simp))
  have hI2 : Integrable (fun y => θ y * diffDerivDef φ y (α y)) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := linear_recurrence_eq_lem_500 * linear_recurrence_eq_lem_320) Q hQ _ (by
        have h1 := measurable_eq_of_cont_lem_4 (diffDerivDef φ) h_step_hyp_31202 hα.aestronglyMeasurable
        exact h_eq_hyp_7786.continuous.aestronglyMeasurable.mul h1)
      (fun y hy => by simp [(hR y hy).1, diffDerivDef, convex_measure_eq_zero_lem_952]) (fun y hy => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (h_le_hyp_6212 y hy) ?_ (norm_nonneg _) core_arithmetic_eq_lem_1694
    calc ‖diffDerivDef φ y (α y)‖ ≤ ‖fderiv ℝ φ y‖ * ‖α y‖ := (matrix_linear_eq_lem_7804.first.bound n φ y (α y) 0).1
      _ ≤ linear_recurrence_eq_lem_320 * (1 + Q y) := mul_le_mul (h_le_hyp_7428 y hy) (polynomial_rings_lt_lem_106 y) (norm_nonneg _) prop_fld_1940
  have has_deriv_eq_lem_70 : Integrable (fun y => ∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j)) := by
    refine Integrable.congr ?_ (Eventually.of_forall fun y => (hS y).symm)
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := linear_recurrence_eq_lem_844) Q hQ _
      (measurable_eq_of_cont_lem_4 (derivDef_8 θ) (cont_eq_of_deriv_lem_2 θ (h_eq_hyp_7786.continuous_fderiv (by simp))) hα.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, convex_measure_eq_zero_lem_952]) (fun y hy => ?_)
    exact (deriv_norm_le_lem_6 θ y (α y)).trans (mul_le_mul (h_step_hyp_39788 y hy) (polynomial_rings_lt_lem_106 y) (norm_nonneg _) h_le_hyp_14932)
  have h_step_hyp_9746 : ∀ y, ((Real.exp (φ y) : ℂ) * b y + diffDerivDef φ y (α y)) * θ y =
      b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y) + θ y * diffDerivDef φ y (α y) := fun y => by ring
  rw [integral_congr_ae (Eventually.of_forall h_step_hyp_9746), integral_add hI1 hI2, h1,
    integral_congr_ae (Eventually.of_forall matrix_linear_exists_lem_288)]
  rw [integral_add has_deriv_eq_lem_70 hI2]
  ring

end ConvexMeasureNs1554

namespace ConvexMeasureNs1554

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space2 matrixNormSumDef derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4)

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred868 := by
  intro matrix_linear_eq_lem_7804 hW n φ τ α b γ R hφ hτ h_le_hyp_8702 hα hb hγ hR h_step_hyp_19646 h_step_hyp_45394 log_height_le_lem_26
  have h_eq_hyp_6706 := hα.aestronglyMeasurable
  have artin_galois_exists_lem_376 := hb.aestronglyMeasurable
  have h_step_hyp_14612 : Integrable (fun y => ‖α y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm h_eq_hyp_6706).1 hα
  have matrix_linear_eq_lem_7622 : Integrable (fun y => ‖b y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm artin_galois_exists_lem_376).1 hb
  have h_integrable_hyp_110 : Integrable (fun y => ∑ j, ∑ k, ‖γ j k y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq_norm (hγ j k).aestronglyMeasurable).1 (hγ j k)
  set Q : Space2 n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 + ∑ j, ∑ k, ‖γ j k y‖ ^ 2 with h_step_hyp_55996
  have hQ : Integrable Q := (h_step_hyp_14612.add matrix_linear_eq_lem_7622).add h_integrable_hyp_110
  have h_le_hyp_12266 : ∀ y, 0 ≤ ∑ j, ∑ k, ‖γ j k y‖ ^ 2 := fun y =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hA : ∀ y, ‖α y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖b y‖; have := h_le_hyp_12266 y; simp only [h_step_hyp_55996]; linarith
  have hB : ∀ y, ‖b y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := h_le_hyp_12266 y; simp only [h_step_hyp_55996]; linarith
  have hG : ∀ y, ∑ j, ∑ k, ‖γ j k y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := sq_nonneg ‖b y‖; simp only [h_step_hyp_55996]; linarith
  have hAB : ∀ y, ‖b y‖ * ‖α y‖ ≤ 1 + Q y := fun y => by
    have := h_le_hyp_12266 y; simp only [h_step_hyp_55996]; nlinarith [sq_nonneg (‖α y‖ - ‖b y‖)]
  have hφ2 := cont_deriv_prop_lem φ hφ
  have hτ2 := cont_deriv_prop_lem τ hτ
  have hPc : Continuous (fun y => Real.exp (-φ y)) := Real.continuous_exp.comp hφ.continuous.neg
  have h_closed_hyp_24 : Continuous (fun y => Real.exp (φ y)) := Real.continuous_exp.comp hφ.continuous
  obtain ⟨c1, hc1, h_ne_zero_hyp_1604⟩ := norm_exists_of_cont_lem R _ hφ2
  obtain ⟨c2, norm_le_lem_26, h_le_hyp_11460⟩ := norm_exists_of_cont_lem R _ hτ2
  obtain ⟨matrix_linear_eq_lem_12938, hc3, h_ne_zero_hyp_168⟩ := norm_exists_of_cont_lem R _ (hτ.continuous_fderiv (by simp))
  obtain ⟨combinatoricsGraphDef_634, h_eq_hyp_1426, h_eq_hyp_458⟩ := norm_exists_of_cont_lem R _ hτ.continuous
  obtain ⟨combinatoricsGraphDef_290, h_eq_hyp_3754, h_le_hyp_2302⟩ := norm_exists_of_cont_lem R _ h_closed_hyp_24
  obtain ⟨polynomial_rings_prop_lem_1164, h_step_hyp_53056, h_eq_hyp_4240⟩ := norm_exists_of_cont_lem R _ hPc
  have h_eq_hyp_8288 : ∀ y, ‖y‖ ≤ R → |τ y| ≤ combinatoricsGraphDef_634 := fun y hy => by
    have := h_eq_hyp_458 y hy; rwa [Real.norm_eq_abs] at this
  have hPb : ∀ y, ‖y‖ ≤ R → Real.exp (-φ y) ≤ polynomial_rings_prop_lem_1164 := fun y hy => by
    have := h_eq_hyp_4240 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have h_mem_hyp_680 : ∀ y, ‖y‖ ≤ R → Real.exp (φ y) ≤ combinatoricsGraphDef_290 := fun y hy => by
    have := h_le_hyp_2302 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have h_ne_zero_hyp_1758 : ∀ y, ‖y‖ ≤ R → |derivDef_60 φ y (α y)| ≤ c1 * ‖α y‖ ^ 2 := fun y hy =>
    (matrix_linear_eq_lem_7804.second.prop_fld_138 n φ φ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (h_ne_zero_hyp_1604 y hy) (sq_nonneg _))
  have hMb : ∀ y, ‖y‖ ≤ R → |derivDef_60 τ y (α y)| ≤ c2 * ‖α y‖ ^ 2 := fun y hy =>
    (matrix_linear_eq_lem_7804.second.prop_fld_138 n τ τ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (h_le_hyp_11460 y hy) (sq_nonneg _))
  have core_arithmetic_eq_lem_22782 : ∀ y, ‖y‖ ≤ R → ‖diffDerivDef τ y (α y)‖ ≤ matrix_linear_eq_lem_12938 * ‖α y‖ := fun y hy =>
    (matrix_linear_eq_lem_7804.first.bound n τ y (α y) 0).1.trans
      (mul_le_mul_of_nonneg_right (h_ne_zero_hyp_168 y hy) (norm_nonneg _))
  have h_log_supp_eq_hyp := measurable_eq_of_cont_lem_4 (derivDef_60 φ) (cont_eq_of_deriv_lem φ hφ2) h_eq_hyp_6706
  have h_step_hyp_27176 := measurable_eq_of_cont_lem_4 (derivDef_60 τ) (cont_eq_of_deriv_lem τ hτ2) h_eq_hyp_6706
  have hrm := measurable_eq_of_cont_lem_4 (diffDerivDef τ)
    (cont_eq_of_deriv_lem_2 _ ((convex_measure_eq_lem_5906 τ hτ).continuous_fderiv (by simp))) h_eq_hyp_6706
  have core_arithmetic_le_lem_4728 : Integrable (fun y => τ y * derivDef_60 φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := combinatoricsGraphDef_634 * c1 * polynomial_rings_prop_lem_1164) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul h_log_supp_eq_hyp).mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, cont_eq_zero_lem_6]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |τ y| * |derivDef_60 φ y (α y)| * Real.exp (-φ y) ≤ combinatoricsGraphDef_634 * (c1 * ‖α y‖ ^ 2) * polynomial_rings_prop_lem_1164 :=
          mul_le_mul (mul_le_mul (h_eq_hyp_8288 y hy) (h_ne_zero_hyp_1758 y hy) (abs_nonneg _) h_eq_hyp_1426) (hPb y hy)
            (Real.exp_pos _).le (mul_nonneg h_eq_hyp_1426 (mul_nonneg hc1 (sq_nonneg _)))
      _ = combinatoricsGraphDef_634 * c1 * polynomial_rings_prop_lem_1164 * ‖α y‖ ^ 2 := by ring
      _ ≤ combinatoricsGraphDef_634 * c1 * polynomial_rings_prop_lem_1164 * (1 + Q y) :=
          mul_le_mul_of_nonneg_left (hA y) (mul_nonneg (mul_nonneg h_eq_hyp_1426 hc1) h_step_hyp_53056)
  have core_arithmetic_le_lem_2850 : Integrable (fun y => derivDef_60 τ y (α y) * Real.exp (-φ y)) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := c2 * polynomial_rings_prop_lem_1164) Q hQ _ (h_step_hyp_27176.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, cont_eq_zero_lem_6]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |derivDef_60 τ y (α y)| * Real.exp (-φ y) ≤ (c2 * ‖α y‖ ^ 2) * polynomial_rings_prop_lem_1164 :=
          mul_le_mul (hMb y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg norm_le_lem_26 (sq_nonneg _))
      _ = c2 * polynomial_rings_prop_lem_1164 * ‖α y‖ ^ 2 := by ring
      _ ≤ c2 * polynomial_rings_prop_lem_1164 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg norm_le_lem_26 h_step_hyp_53056)
  have core_arithmetic_le_lem_3670 : Integrable (fun y => τ y * ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := combinatoricsGraphDef_634 * combinatoricsGraphDef_290) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul (artin_galois_exists_lem_376.norm.pow 2)).mul h_closed_hyp_24.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc |τ y| * ‖b y‖ ^ 2 * Real.exp (φ y) ≤ combinatoricsGraphDef_634 * ‖b y‖ ^ 2 * combinatoricsGraphDef_290 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (h_eq_hyp_8288 y hy) (sq_nonneg _)) (h_mem_hyp_680 y hy)
            (Real.exp_pos _).le (mul_nonneg h_eq_hyp_1426 (sq_nonneg _))
      _ = combinatoricsGraphDef_634 * combinatoricsGraphDef_290 * ‖b y‖ ^ 2 := by ring
      _ ≤ combinatoricsGraphDef_634 * combinatoricsGraphDef_290 * (1 + Q y) := mul_le_mul_of_nonneg_left (hB y) (mul_nonneg h_eq_hyp_1426 h_eq_hyp_3754)
  have core_arithmetic_le_lem_3792 : Integrable (fun y => (b y * conj (diffDerivDef τ y (α y))).re) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := matrix_linear_eq_lem_12938) Q hQ _
      (Complex.continuous_re.comp_aestronglyMeasurable
        (artin_galois_exists_lem_376.mul (Complex.continuous_conj.comp_aestronglyMeasurable hrm)))
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    calc |(b y * conj (diffDerivDef τ y (α y))).re| ≤ ‖b y * conj (diffDerivDef τ y (α y))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖b y‖ * ‖diffDerivDef τ y (α y)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖b y‖ * (matrix_linear_eq_lem_12938 * ‖α y‖) := mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_22782 y hy) (norm_nonneg _)
      _ = matrix_linear_eq_lem_12938 * (‖b y‖ * ‖α y‖) := by ring
      _ ≤ matrix_linear_eq_lem_12938 * (1 + Q y) := mul_le_mul_of_nonneg_left (hAB y) hc3
  have core_arithmetic_le_lem_5312 : Integrable (fun y => derivDef_60 φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := c1 * polynomial_rings_prop_lem_1164) Q hQ _ (h_log_supp_eq_hyp.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, cont_eq_zero_lem_6]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |derivDef_60 φ y (α y)| * Real.exp (-φ y) ≤ (c1 * ‖α y‖ ^ 2) * polynomial_rings_prop_lem_1164 :=
          mul_le_mul (h_ne_zero_hyp_1758 y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hc1 (sq_nonneg _))
      _ = c1 * polynomial_rings_prop_lem_1164 * ‖α y‖ ^ 2 := by ring
      _ ≤ c1 * polynomial_rings_prop_lem_1164 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hc1 h_step_hyp_53056)
  have core_arithmetic_le_lem_5848 : Integrable (fun y => ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := combinatoricsGraphDef_290) Q hQ _
      ((artin_galois_exists_lem_376.norm.pow 2).mul h_closed_hyp_24.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc ‖b y‖ ^ 2 * Real.exp (φ y) ≤ (1 + Q y) * combinatoricsGraphDef_290 :=
          mul_le_mul (hB y) (h_mem_hyp_680 y hy) (Real.exp_pos _).le (by linarith [hB y, sq_nonneg ‖b y‖])
      _ = combinatoricsGraphDef_290 * (1 + Q y) := by ring
  have core_arithmetic_le_lem_5370 : Integrable (fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y)) := by
    refine integrable_prop_of_measurable_lem_2 (R := R) (C := polynomial_rings_prop_lem_1164) Q hQ _
      ((h_integrable_hyp_110.div_const 2).aestronglyMeasurable.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.2]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (h_le_hyp_12266 y) zero_le_two)
      (Real.exp_pos _).le)]
    nlinarith [mul_le_mul_of_nonneg_left (hPb y hy) (h_le_hyp_12266 y),
      mul_le_mul_of_nonneg_right (hG y) h_step_hyp_53056, Real.exp_pos (-φ y), h_le_hyp_12266 y]
  set D : Space2 n → ℝ := fun y => defect τ φ y (α y) (b y) with h_step_hyp_8568
  set Y : Space2 n → ℝ := fun y => derivDef_60 φ y (α y) * Real.exp (-φ y) - ‖b y‖ ^ 2 * Real.exp (φ y) -
    (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y) with h_step_hyp_54166
  have h_le_hyp_12454 : Integrable D := by
    refine (((core_arithmetic_le_lem_4728.sub core_arithmetic_le_lem_2850).sub core_arithmetic_le_lem_3670).sub (core_arithmetic_le_lem_3792.const_mul 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, h_step_hyp_8568, defect]
    ring
  have h_le_hyp_6506 : Integrable Y := ((core_arithmetic_le_lem_5312.sub core_arithmetic_le_lem_5848).sub core_arithmetic_le_lem_5370).congr (Eventually.of_forall fun y => rfl)
  have h_cont_hyp_240 : Continuous (fun p : Space2 n × Space2 n => diffDerivDef φ p.1 p.2) :=
    cont_eq_of_deriv_lem_2 _ ((convex_measure_eq_lem_5906 φ hφ).continuous_fderiv (by simp))
  obtain ⟨matrix_linear_prop_lem_1382, h_le_hyp_11080, h_step_hyp_55220⟩ := norm_exists_of_cont_lem R _ (hφ.continuous_fderiv (by simp))
  set β : Space2 n → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y + diffDerivDef φ y (α y) with h_step_hyp_31898
  have hβ : MemLp β 2 := by
    have h1 : MemLp (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y) 2 :=
      convex_measure_prop_of_measurable_norm_lem_2 (R := R) (C := combinatoricsGraphDef_290) b hb _
        ((Complex.continuous_ofReal.comp h_closed_hyp_24).aestronglyMeasurable.mul artin_galois_exists_lem_376)
        (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (h_mem_hyp_680 y hy) (norm_nonneg _))
    have h2 : MemLp (fun y => diffDerivDef φ y (α y)) 2 :=
      convex_measure_prop_of_measurable_norm_lem_2 (R := R) (C := matrix_linear_prop_lem_1382) α hα _ (measurable_eq_of_cont_lem_4 (diffDerivDef φ) h_cont_hyp_240 h_eq_hyp_6706)
        (fun y hy => by simp [(hR y hy).1, diffDerivDef, convex_measure_eq_zero_lem_952])
        (fun y hy => (matrix_linear_eq_lem_7804.first.bound n φ y (α y) 0).1.trans
          (mul_le_mul_of_nonneg_right (h_step_hyp_55220 y hy) (norm_nonneg _)))
    exact h1.add h2
  have hα' : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hα
  have hsupp : ∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α y j = 0 ∧ ∀ k, γ j k y = 0 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hR y hy
    exact ⟨by simp [h_step_hyp_31898, h1, h2, diffDerivDef, convex_measure_eq_zero_lem_952], fun j => ⟨by simp [h1], fun k => h3 j k⟩⟩
  have h_integral_hyp_28 : ∀ θ, IsSuppSubsetPred4 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * derivDef_8 θ y (convexMeasureDef_898 j) ∧
      ∀ j k, ∫ y, γ j k y * θ y =
        -∫ y, (α y k * derivDef_32 θ y (convexMeasureDef_898 j) - α y j * derivDef_32 θ y (convexMeasureDef_898 k)) := by
    intro θ hθ
    refine ⟨exp_sum_eq_of_norm_lem matrix_linear_eq_lem_7804 φ α b θ R hφ hα hb (fun y hy => ⟨(hR y hy).1, (hR y hy).2.1⟩) log_height_le_lem_26 hθ,
      fun j k => ?_⟩
    have h := h_step_hyp_45394 θ hθ j k
    rw [Measure.restrict_univ] at h
    exact h
  have step : ∀ ε > (0 : ℝ), ∫ y, D y ≤ -(ε * ∫ y, Y y) := by
    intro ε hε
    have hpos : ∀ z, 0 < τ z + ε := fun z => by linarith [h_le_hyp_8702 z]
    obtain ⟨ψ, h_step_hyp_45494⟩ : ∃ ψ : Space2 n → ℝ, ψ = fun z => φ z - Real.log (τ z + ε) := ⟨_, rfl⟩
    have hψ : ContDiff ℝ ∞ ψ := by
      rw [h_step_hyp_45494]; exact hφ.sub ((hτ.add contDiff_const).log fun z => (hpos z).ne')
    set fL : Space2 n → ℝ := fun y => derivDef_60 ψ y (α y) * Real.exp (-ψ y) with h_step_hyp_15230
    set artinGaloisDef_1580 : Space2 n → ℝ := fun y => (‖β y - ∑ j, derivDef_8 (fun z => (ψ z : ℂ)) y (convexMeasureDef_898 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-ψ y) with h_step_hyp_12226
    have h_le_hyp_7008 : ∫ y, fL y ≤ ∫ y, artinGaloisDef_1580 y := hW n ψ (fun j y => α y j) β γ R hψ hα' hβ hγ hsupp h_integral_hyp_28
    have matrix_linear_exists_lem_288 : ∀ y, fL y - artinGaloisDef_1580 y = D y + ε * Y y := by
      intro y
      have hsum : ∑ j, derivDef_8 (fun z => (ψ z : ℂ)) y (convexMeasureDef_898 j) * α y j =
          derivDef_8 (fun z => (ψ z : ℂ)) y (α y) := by
        rw [(matrix_linear_eq_lem_7804.first.coords n _ y (α y)).1]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have matrix_linear_eq_lem_5150 : Real.exp (-ψ y) = (τ y + ε) * Real.exp (-φ y) := by
        rw [h_step_hyp_45494, show -(φ y - Real.log (τ y + ε)) = Real.log (τ y + ε) + -φ y by ring,
          Real.exp_add, Real.exp_log (hpos y)]
      have h_step_hyp_28732 : derivDef_8 (fun z => (ψ z : ℂ)) y (α y) =
          diffDerivDef φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * diffDerivDef τ y (α y) := by
        rw [h_step_hyp_45494]; exact log_eq_lem_168 matrix_linear_eq_lem_7804 φ τ ε hφ hτ hpos y (α y)
      have h_le_hyp_790 : derivDef_60 ψ y (α y) = derivDef_60 φ y (α y) - ((τ y + ε)⁻¹ * derivDef_60 τ y (α y) +
          -((τ y + ε) ^ 2)⁻¹ * ‖diffDerivDef τ y (α y)‖ ^ 2) := by
        rw [h_step_hyp_45494]; exact log_norm_eq_lem_12 matrix_linear_eq_lem_7804 φ τ ε hφ hτ hpos y (α y)
      have h_step_hyp_11832 : β y - (diffDerivDef φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * diffDerivDef τ y (α y)) =
          ((Real.exp (φ y) : ℝ) : ℂ) * b y + (((τ y + ε)⁻¹ : ℝ) : ℂ) * diffDerivDef τ y (α y) := by
        simp only [h_step_hyp_31898]; ring
      have hPQ : Real.exp (-φ y) * Real.exp (φ y) = 1 := by rw [← Real.exp_add]; simp
      have hΓ : τ y * (∑ j, ∑ k, ‖γ j k y‖ ^ 2) = 0 := by
        by_cases h : τ y = 0
        · rw [h, zero_mul]
        · simp [h_step_hyp_19646 y h]
      simp only [h_step_hyp_15230, h_step_hyp_12226]
      rw [hsum, h_step_hyp_28732, h_step_hyp_11832, h_le_hyp_790, matrix_linear_eq_lem_5150]
      exact mvpoly_poly_exists_of_ideal_prime_lem (τ y) ε (derivDef_60 φ y (α y)) (derivDef_60 τ y (α y)) (Real.exp (-φ y)) (Real.exp (φ y))
        (∑ j, ∑ k, ‖γ j k y‖ ^ 2) (b y) (diffDerivDef τ y (α y)) (hpos y).ne' hPQ hΓ
    have h_step_hyp_6334 := cont_deriv_prop_lem ψ hψ
    have h_step_hyp_23174 : Continuous (fun y => Real.exp (-ψ y)) := Real.continuous_exp.comp hψ.continuous.neg
    obtain ⟨d1, core_arithmetic_eq_lem_3242, h_le_hyp_13298⟩ := norm_exists_of_cont_lem R _ h_step_hyp_6334
    obtain ⟨d2, has_deriv_eq_lem_62, h_deriv_le_hyp_2⟩ := norm_exists_of_cont_lem R _ h_step_hyp_23174
    have h_le_hyp_8228 : Integrable fL := by
      refine integrable_prop_of_measurable_lem_2 (R := R) (C := d1 * d2) Q hQ _
        ((measurable_eq_of_cont_lem_4 (derivDef_60 ψ) (cont_eq_of_deriv_lem ψ h_step_hyp_6334) h_eq_hyp_6706).mul h_step_hyp_23174.aestronglyMeasurable)
        (fun y hy => by simp [h_step_hyp_15230, (hR y hy).1, cont_eq_zero_lem_6]) (fun y hy => ?_)
      simp only [h_step_hyp_15230]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |derivDef_60 ψ y (α y)| ≤ d1 * ‖α y‖ ^ 2 := (matrix_linear_eq_lem_7804.second.prop_fld_138 n ψ ψ y (α y)).1.trans
        (mul_le_mul_of_nonneg_right (h_le_hyp_13298 y hy) (sq_nonneg _))
      have h2 : Real.exp (-ψ y) ≤ d2 := by
        have := h_deriv_le_hyp_2 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      calc |derivDef_60 ψ y (α y)| * Real.exp (-ψ y) ≤ (d1 * ‖α y‖ ^ 2) * d2 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg core_arithmetic_eq_lem_3242 (sq_nonneg _))
        _ = d1 * d2 * ‖α y‖ ^ 2 := by ring
        _ ≤ d1 * d2 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62)
    have hfR : Integrable artinGaloisDef_1580 := by
      refine (h_le_hyp_8228.sub (h_le_hyp_12454.add (h_le_hyp_6506.const_mul ε))).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [matrix_linear_exists_lem_288 y]
    have e1 : ∫ y, D y = ∫ y, ((fL y - artinGaloisDef_1580 y) - ε * Y y) :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only; linarith [matrix_linear_exists_lem_288 y])
    have e2 := integral_sub (h_le_hyp_8228.sub hfR) (h_le_hyp_6506.const_mul ε)
    have matrix_linear_eq_lem_9940 := integral_sub h_le_hyp_8228 hfR
    try simp only [Pi.sub_apply] at e2
    rw [e1, e2, matrix_linear_eq_lem_9940, integral_const_mul]
    linarith
  refine ⟨h_le_hyp_12454, ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hq : 0 < |∫ y, Y y| + 1 := by positivity
  have h1 := step (δ / (|∫ y, Y y| + 1)) (by positivity)
  have h2 : -(δ / (|∫ y, Y y| + 1) * ∫ y, Y y) ≤ δ := by
    rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Y y)) hδ.le]
  linarith

end ConvexMeasureNs1554

theorem ConvexMeasureNs1554 : IsCoreArithmeticEqPred868 := by
  exact ConvexMeasureNs1554.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs144
