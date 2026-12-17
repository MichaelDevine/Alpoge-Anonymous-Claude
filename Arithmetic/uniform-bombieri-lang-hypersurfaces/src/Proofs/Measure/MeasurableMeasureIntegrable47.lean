import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs4856

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083)

variable {n : ℕ}

lemma continuous_of_complex_deriv_lem_5 (g : AuxStruct22 n → ℂ) (hg : Continuous (fderiv ℝ g)) :
    Continuous (fun p : AuxStruct22 n × AuxStruct22 n => aux_sym_310 g p.1 p.2) := by
  unfold aux_sym_310; fun_prop

lemma continuous_of_deriv_lem (f : AuxStruct22 n → ℝ) (hf : Continuous (fderiv ℝ (fderiv ℝ f))) :
    Continuous (fun p : AuxStruct22 n × AuxStruct22 n => aux_sym_3547 f p.1 p.2) := by
  unfold aux_sym_3547; fun_prop

lemma measurable_measure_of_continuous_lem {E : Type} [TopologicalSpace E] (F : AuxStruct22 n → AuxStruct22 n → E)
    (hF : Continuous (fun p : AuxStruct22 n × AuxStruct22 n => F p.1 p.2)) {a : AuxStruct22 n → AuxStruct22 n}
    (ha : AEStronglyMeasurable a volume) : AEStronglyMeasurable (fun y => F y (a y)) volume :=
  hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha)

lemma complex_lem_292 (f : AuxStruct22 n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma deriv_continuous_lem (f : AuxStruct22 n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (contDiff_infty_iff_fderiv.1 hf).2.continuous_fderiv (by simp)

lemma deriv_norm_le_of_complex_lem_4 (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n) : ‖aux_sym_310 g y v‖ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := by
  unfold aux_sym_310
  have h1 := (fderiv ℝ g y).le_opNorm v
  have h2 := (fderiv ℝ g y).le_opNorm (Complex.I • v)
  have h3 : ‖(Complex.I • v : AuxStruct22 n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h4 := norm_sub_le (fderiv ℝ g y v) (Complex.I * fderiv ℝ g y (Complex.I • v))
  rw [norm_mul, Complex.norm_I, one_mul] at h4
  rw [h3] at h2
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h5, div_le_iff₀ (by norm_num)]
  linarith

lemma integrable_of_measurable_measure_lem {E : Type} [NormedAddCommGroup E] {R C : ℝ} (Q : AuxStruct22 n → ℝ)
    (hQ : Integrable Q) (g : AuxStruct22 n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (aux_sym_7472 : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * (1 + Q y)) :
    Integrable g := by
  have hI : Integrable ((closedBall (0 : AuxStruct22 n) R).indicator (fun y => C * (1 + Q y))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact Integrable.const_mul
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).add hQ.integrableOn) C
  refine hI.mono' hg (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · rw [indicator_of_mem (by simpa using hy)]
    exact aux_sym_7472 y hy
  · rw [hout y (lt_of_not_ge hy)]
    simp [indicator, hy]

lemma of_measurable_measure_lem_7 {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {R C : ℝ}
    (h : AuxStruct22 n → F) (hh : MemLp h 2) (g : AuxStruct22 n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (aux_sym_7472 : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * ‖h y‖) :
    MemLp g 2 := by
  refine (hh.norm.const_smul |C|).of_le hg (Eventually.of_forall fun y => ?_)
  have hC : C * ‖h y‖ ≤ |C| * ‖h y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs, abs_norm]
  by_cases hy : ‖y‖ ≤ R
  · exact (aux_sym_7472 y hy).trans hC
  · rw [hout y (lt_of_not_ge hy), norm_zero]; positivity

lemma norm_le_of_continuous_lem {E : Type} [NormedAddCommGroup E] (R : ℝ) (f : AuxStruct22 n → E) (hf : Continuous f) :
    ∃ c, 0 ≤ c ∧ ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : AuxStruct22 n) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun y hy => (hc y (by simpa using hy)).trans (le_max_left _ _)⟩

lemma aux_sym_299 (T E L M P Q Γ : ℝ) (B r : ℂ) (hs : T + E ≠ 0) (hPQ : P * Q = 1) (hΓ : T * Γ = 0) :
    (L - ((T + E)⁻¹ * M + -((T + E) ^ 2)⁻¹ * ‖r‖ ^ 2)) * ((T + E) * P) -
      (‖(Q : ℂ) * B + ((T + E)⁻¹ : ℝ) * r‖ ^ 2 + Γ / 2) * ((T + E) * P) =
    ((T * L - M) * P - T * ‖B‖ ^ 2 * Q - 2 * (B * conj r).re) +
      E * (L * P - ‖B‖ ^ 2 * Q - Γ / 2 * P) := by
  set s := T + E with h_step_2211
  set u := s⁻¹ with h_step_37092
  have hu : u * s = 1 := inv_mul_cancel₀ hs
  have hu2 : (s ^ 2)⁻¹ = u ^ 2 := by rw [h_step_37092, inv_pow]
  rw [hu2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (-M * P - 2 * (B.re * r.re + B.im * r.im) * Q * P) * hu +
    (-s * (B.re * B.re + B.im * B.im) * Q - 2 * (B.re * r.re + B.im * r.im)) * hPQ +
    (-P / 2) * hΓ

end AuxNs4856

namespace AuxNs4856

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083)

variable {n : ℕ}

lemma eq_zero_of_complex_lem_143 (g : AuxStruct22 n → ℂ) (y : AuxStruct22 n) : aux_sym_310 g y 0 = 0 := by simp [aux_sym_310]

lemma aux_eq_zero_lem_1382 (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : aux_sym_3547 f y 0 = 0 := by simp [aux_sym_3547]

lemma aux_le_lem_3284 (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma deriv_log_eq_lem (ε : ℝ) : deriv (fun t => Real.log (t + ε)) = fun t => (t + ε)⁻¹ :=
  funext fun t => by rw [deriv_comp_add_const Real.log ε t, Real.deriv_log]

lemma deriv_eq_lem_26 (ε t : ℝ) : deriv (fun t => (t + ε)⁻¹) t = -((t + ε) ^ 2)⁻¹ := by
  have h := deriv_comp_add_const (fun x : ℝ => x⁻¹) ε t
  beta_reduce at h
  rw [h, deriv_inv]

lemma norm_log_lem_2 (aux_sym_6199 : AuxStruct41) (φ τ : AuxStruct22 n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : AuxStruct22 n) :
    aux_sym_3547 (fun z => φ z - Real.log (τ z + ε)) y v =
      aux_sym_3547 φ y v - ((τ y + ε)⁻¹ * aux_sym_3547 τ y v + -((τ y + ε) ^ 2)⁻¹ * ‖complexDef_197 τ y v‖ ^ 2) := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have h1 := (aux_sym_6199.second.fld_240 n φ (fun z => Real.log (τ z + ε)) 0 y v
    (hφ.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))).2.1
  rw [h1]
  congr 1
  have hl : ContDiffAt ℝ 2 Real.log (τ y + ε) := Real.contDiffAt_log.2 (hpos y).ne'
  have hχ : ContDiffAt ℝ 2 (fun t => Real.log (t + ε)) (τ y) :=
    hl.comp (τ y) (contDiffAt_id.add contDiffAt_const)
  have h2 := aux_sym_6199.aux_sym_3547.2.2.1 (AuxStruct22 n) (fun t => Real.log (t + ε)) τ y v
    (hτ.contDiffAt.of_le (by simp)) hχ
  rw [deriv_log_eq_lem, deriv_eq_lem_26] at h2
  exact h2

lemma complex_log_lem_8 (aux_sym_6199 : AuxStruct41) (φ τ : AuxStruct22 n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : AuxStruct22 n) :
    aux_sym_310 (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      complexDef_197 φ y v - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complexDef_197 τ y v := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have e : (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) =
      fun z => (φ z : ℂ) - (Real.log (τ z + ε) : ℂ) := funext fun z => by push_cast; ring
  rw [e, (aux_sym_6199.first.ring n _ _ y v ((complex_lem_292 φ hφ).differentiable (by simp) y)
    ((complex_lem_292 _ hg).differentiable (by simp) y)).2.2.1]
  have h3 := aux_sym_6199.first.real n (fun t => Real.log (t + ε)) τ y v (hτ.differentiable (by simp) y)
    ((differentiableAt_id.add_const ε).log (hpos y).ne')
  rw [deriv_log_eq_lem] at h3
  have h_step_54981 : aux_sym_310 (fun z => ((Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      (((τ y + ε)⁻¹ : ℝ) : ℂ) * complexDef_197 τ y v := h3
  rw [h_step_54981]
  rfl

lemma integral_complex_of_norm_lem_2 (aux_sym_6199 : AuxStruct41) (φ : AuxStruct22 n → ℝ) (α : AuxStruct22 n → AuxStruct22 n) (b θ : AuxStruct22 n → ℂ)
    (R : ℝ) (hφ : ContDiff ℝ ∞ φ) (hα : MemLp α 2) (hb : MemLp b 2)
    (hR : ∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0)
    (aux_sym_2075 : integralComplexSumDef univ (fun y => Real.exp (-φ y) • α y) b) (hθ : auxDef_8083 univ θ) :
    ∫ y, ((Real.exp (φ y) : ℂ) * b y + complexDef_197 φ y (α y)) * θ y =
      -∫ y, ∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j) := by
  have hE : ContDiff ℝ ∞ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) :=
    complex_lem_292 _ (Real.contDiff_exp.comp hφ)
  have h_step_21121 := aux_sym_6199.second.parts n univ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) θ 0 isOpen_univ
    hE.contDiffOn hθ
  have h_step_44774 : ContDiff ℝ ∞ θ := hθ.1
  have h1 := aux_sym_2075 _ h_step_21121.1
  rw [Measure.restrict_univ] at h1
  beta_reduce at h1
  have h_step_8983 : ∀ y v, aux_sym_310 θ y v = ∑ j, v j * aux_sym_310 θ y (aux_decl_1015 j) :=
    fun y v => (aux_sym_6199.first.coords n θ y v).1
  have aux_sym_2202 : ∀ y, ∑ j, (Real.exp (-φ y) • α y) j *
      aux_sym_310 (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y (aux_decl_1015 j) =
      ∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j) + θ y * complexDef_197 φ y (α y) := by
    intro y
    have hm : ∀ v, aux_sym_310 (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y v =
        (Real.exp (φ y) : ℂ) * aux_sym_310 θ y v + aux_sym_310 (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v * θ y :=
      fun v => (aux_sym_6199.first.ring n _ θ y v (hE.differentiable (by simp) y)
        (h_step_44774.differentiable (by simp) y)).2.2.2.2.1
    have hr : ∀ v, aux_sym_310 (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v =
        (Real.exp (φ y) : ℂ) * complexDef_197 φ y v := fun v => by
      have := aux_sym_6199.first.real n Real.exp φ y v (hφ.differentiable (by simp) y)
        Real.differentiableAt_exp
      rw [Real.deriv_exp] at this
      exact this
    have hc : complexDef_197 φ y (α y) = ∑ j, α y j * complexDef_197 φ y (aux_decl_1015 j) :=
      (aux_sym_6199.first.coords n (fun z => (φ z : ℂ)) y (α y)).1
    have aux_sym_4200 : ((Real.exp (-φ y) : ℝ) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    simp only [hm, hr, Pi.smul_apply, Complex.real_smul]
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (α y j * aux_sym_310 θ y (aux_decl_1015 j) +
      α y j * complexDef_197 φ y (aux_decl_1015 j) * θ y) * aux_sym_4200
  have hS : ∀ y, ∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j) = aux_sym_310 θ y (α y) := fun y => (h_step_8983 y _).symm
  set Q : AuxStruct22 n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 with h_step_49587
  have hQ : Integrable Q := ((memLp_two_iff_integrable_sq_norm hα.aestronglyMeasurable).1 hα).add
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)
  have aux_sym_4153 : ∀ y, ‖α y‖ ≤ 1 + Q y := fun y => by
    have := aux_le_lem_3284 ‖α y‖; have := sq_nonneg ‖b y‖; simp only [h_step_49587]; linarith
  have hb1 : ∀ y, ‖b y‖ ≤ 1 + Q y := fun y => by
    have := aux_le_lem_3284 ‖b y‖; have := sq_nonneg ‖α y‖; simp only [h_step_49587]; linarith
  have h_step_12051 : Continuous (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) := h_step_21121.1.1.continuous
  obtain ⟨aux_sym_5336, aux_sym_6640, h_step_12079⟩ := norm_le_of_continuous_lem R _ h_step_12051
  obtain ⟨aux_sym_5555, aux_sym_969, h_step_22335⟩ := norm_le_of_continuous_lem R _ h_step_44774.continuous
  obtain ⟨aux_sym_3657, aux_sym_9068, h_step_26573⟩ := norm_le_of_continuous_lem R _ (hφ.continuous_fderiv (by simp))
  obtain ⟨aux_sym_9236, h_step_54209, h_step_35138⟩ := norm_le_of_continuous_lem R _ (h_step_44774.continuous_fderiv (by simp))
  have hI1 : Integrable (fun y => b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y)) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := aux_sym_5336) Q hQ _
      (hb.aestronglyMeasurable.mul h_step_12051.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2]) (fun y hy => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (h_step_12079 y hy) (hb1 y) (norm_nonneg _) aux_sym_6640
  have h_step_27535 : Continuous (fun p : AuxStruct22 n × AuxStruct22 n => complexDef_197 φ p.1 p.2) :=
    continuous_of_complex_deriv_lem_5 _ ((complex_lem_292 φ hφ).continuous_fderiv (by simp))
  have hI2 : Integrable (fun y => θ y * complexDef_197 φ y (α y)) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := aux_sym_5555 * aux_sym_3657) Q hQ _ (by
        have h1 := measurable_measure_of_continuous_lem (complexDef_197 φ) h_step_27535 hα.aestronglyMeasurable
        exact h_step_44774.continuous.aestronglyMeasurable.mul h1)
      (fun y hy => by simp [(hR y hy).1, complexDef_197, eq_zero_of_complex_lem_143]) (fun y hy => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (h_step_22335 y hy) ?_ (norm_nonneg _) aux_sym_969
    calc ‖complexDef_197 φ y (α y)‖ ≤ ‖fderiv ℝ φ y‖ * ‖α y‖ := (aux_sym_6199.first.bound n φ y (α y) 0).1
      _ ≤ aux_sym_3657 * (1 + Q y) := mul_le_mul (h_step_26573 y hy) (aux_sym_4153 y) (norm_nonneg _) aux_sym_9068
  have aux_sym_6526 : Integrable (fun y => ∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j)) := by
    refine Integrable.congr ?_ (Eventually.of_forall fun y => (hS y).symm)
    refine integrable_of_measurable_measure_lem (R := R) (C := aux_sym_9236) Q hQ _
      (measurable_measure_of_continuous_lem (aux_sym_310 θ) (continuous_of_complex_deriv_lem_5 θ (h_step_44774.continuous_fderiv (by simp))) hα.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, eq_zero_of_complex_lem_143]) (fun y hy => ?_)
    exact (deriv_norm_le_of_complex_lem_4 θ y (α y)).trans (mul_le_mul (h_step_35138 y hy) (aux_sym_4153 y) (norm_nonneg _) h_step_54209)
  have h_step_8572 : ∀ y, ((Real.exp (φ y) : ℂ) * b y + complexDef_197 φ y (α y)) * θ y =
      b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y) + θ y * complexDef_197 φ y (α y) := fun y => by ring
  rw [integral_congr_ae (Eventually.of_forall h_step_8572), integral_add hI1 hI2, h1,
    integral_congr_ae (Eventually.of_forall aux_sym_2202)]
  rw [integral_add aux_sym_6526 hI2]
  ring

end AuxNs4856

namespace AuxNs4856

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083)

theorem aux_decl_21 : auxDef_4080 := by
  intro aux_sym_6199 hW n φ τ α b γ R hφ hτ h_step_31128 hα hb hγ hR h_step_17397 h_step_40068 aux_sym_2075
  have h_step_38509 := hα.aestronglyMeasurable
  have aux_sym_4348 := hb.aestronglyMeasurable
  have h_step_12877 : Integrable (fun y => ‖α y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm h_step_38509).1 hα
  have aux_sym_6026 : Integrable (fun y => ‖b y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm aux_sym_4348).1 hb
  have h_step_32944 : Integrable (fun y => ∑ j, ∑ k, ‖γ j k y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq_norm (hγ j k).aestronglyMeasurable).1 (hγ j k)
  set Q : AuxStruct22 n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 + ∑ j, ∑ k, ‖γ j k y‖ ^ 2 with h_step_49587
  have hQ : Integrable Q := (h_step_12877.add aux_sym_6026).add h_step_32944
  have h_step_44099 : ∀ y, 0 ≤ ∑ j, ∑ k, ‖γ j k y‖ ^ 2 := fun y =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hA : ∀ y, ‖α y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖b y‖; have := h_step_44099 y; simp only [h_step_49587]; linarith
  have hB : ∀ y, ‖b y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := h_step_44099 y; simp only [h_step_49587]; linarith
  have hG : ∀ y, ∑ j, ∑ k, ‖γ j k y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := sq_nonneg ‖b y‖; simp only [h_step_49587]; linarith
  have hAB : ∀ y, ‖b y‖ * ‖α y‖ ≤ 1 + Q y := fun y => by
    have := h_step_44099 y; simp only [h_step_49587]; nlinarith [sq_nonneg (‖α y‖ - ‖b y‖)]
  have hφ2 := deriv_continuous_lem φ hφ
  have hτ2 := deriv_continuous_lem τ hτ
  have hPc : Continuous (fun y => Real.exp (-φ y)) := Real.continuous_exp.comp hφ.continuous.neg
  have h_step_7328 : Continuous (fun y => Real.exp (φ y)) := Real.continuous_exp.comp hφ.continuous
  obtain ⟨c1, hc1, h_step_43986⟩ := norm_le_of_continuous_lem R _ hφ2
  obtain ⟨c2, aux_sym_514, h_step_41168⟩ := norm_le_of_continuous_lem R _ hτ2
  obtain ⟨aux_sym_10146, hc3, h_step_5009⟩ := norm_le_of_continuous_lem R _ (hτ.continuous_fderiv (by simp))
  obtain ⟨aux_sym_10046, h_step_8279, h_step_2916⟩ := norm_le_of_continuous_lem R _ hτ.continuous
  obtain ⟨aux_sym_4544, h_step_21260, h_step_8424⟩ := norm_le_of_continuous_lem R _ h_step_7328
  obtain ⟨aux_sym_6327, h_step_46974, h_step_24054⟩ := norm_le_of_continuous_lem R _ hPc
  have h_step_47604 : ∀ y, ‖y‖ ≤ R → |τ y| ≤ aux_sym_10046 := fun y hy => by
    have := h_step_2916 y hy; rwa [Real.norm_eq_abs] at this
  have hPb : ∀ y, ‖y‖ ≤ R → Real.exp (-φ y) ≤ aux_sym_6327 := fun y hy => by
    have := h_step_24054 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have h_step_8288 : ∀ y, ‖y‖ ≤ R → Real.exp (φ y) ≤ aux_sym_4544 := fun y hy => by
    have := h_step_8424 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have h_step_47151 : ∀ y, ‖y‖ ≤ R → |aux_sym_3547 φ y (α y)| ≤ c1 * ‖α y‖ ^ 2 := fun y hy =>
    (aux_sym_6199.second.fld_149 n φ φ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (h_step_43986 y hy) (sq_nonneg _))
  have hMb : ∀ y, ‖y‖ ≤ R → |aux_sym_3547 τ y (α y)| ≤ c2 * ‖α y‖ ^ 2 := fun y hy =>
    (aux_sym_6199.second.fld_149 n τ τ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (h_step_41168 y hy) (sq_nonneg _))
  have aux_sym_9763 : ∀ y, ‖y‖ ≤ R → ‖complexDef_197 τ y (α y)‖ ≤ aux_sym_10146 * ‖α y‖ := fun y hy =>
    (aux_sym_6199.first.bound n τ y (α y) 0).1.trans
      (mul_le_mul_of_nonneg_right (h_step_5009 y hy) (norm_nonneg _))
  have h_step_9496 := measurable_measure_of_continuous_lem (aux_sym_3547 φ) (continuous_of_deriv_lem φ hφ2) h_step_38509
  have h_step_24035 := measurable_measure_of_continuous_lem (aux_sym_3547 τ) (continuous_of_deriv_lem τ hτ2) h_step_38509
  have hrm := measurable_measure_of_continuous_lem (complexDef_197 τ)
    (continuous_of_complex_deriv_lem_5 _ ((complex_lem_292 τ hτ).continuous_fderiv (by simp))) h_step_38509
  have aux_sym_7635 : Integrable (fun y => τ y * aux_sym_3547 φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := aux_sym_10046 * c1 * aux_sym_6327) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul h_step_9496).mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, aux_eq_zero_lem_1382]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |τ y| * |aux_sym_3547 φ y (α y)| * Real.exp (-φ y) ≤ aux_sym_10046 * (c1 * ‖α y‖ ^ 2) * aux_sym_6327 :=
          mul_le_mul (mul_le_mul (h_step_47604 y hy) (h_step_47151 y hy) (abs_nonneg _) h_step_8279) (hPb y hy)
            (Real.exp_pos _).le (mul_nonneg h_step_8279 (mul_nonneg hc1 (sq_nonneg _)))
      _ = aux_sym_10046 * c1 * aux_sym_6327 * ‖α y‖ ^ 2 := by ring
      _ ≤ aux_sym_10046 * c1 * aux_sym_6327 * (1 + Q y) :=
          mul_le_mul_of_nonneg_left (hA y) (mul_nonneg (mul_nonneg h_step_8279 hc1) h_step_46974)
  have aux_sym_4725 : Integrable (fun y => aux_sym_3547 τ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := c2 * aux_sym_6327) Q hQ _ (h_step_24035.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, aux_eq_zero_lem_1382]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |aux_sym_3547 τ y (α y)| * Real.exp (-φ y) ≤ (c2 * ‖α y‖ ^ 2) * aux_sym_6327 :=
          mul_le_mul (hMb y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg aux_sym_514 (sq_nonneg _))
      _ = c2 * aux_sym_6327 * ‖α y‖ ^ 2 := by ring
      _ ≤ c2 * aux_sym_6327 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg aux_sym_514 h_step_46974)
  have aux_sym_5959 : Integrable (fun y => τ y * ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := aux_sym_10046 * aux_sym_4544) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul (aux_sym_4348.norm.pow 2)).mul h_step_7328.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc |τ y| * ‖b y‖ ^ 2 * Real.exp (φ y) ≤ aux_sym_10046 * ‖b y‖ ^ 2 * aux_sym_4544 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (h_step_47604 y hy) (sq_nonneg _)) (h_step_8288 y hy)
            (Real.exp_pos _).le (mul_nonneg h_step_8279 (sq_nonneg _))
      _ = aux_sym_10046 * aux_sym_4544 * ‖b y‖ ^ 2 := by ring
      _ ≤ aux_sym_10046 * aux_sym_4544 * (1 + Q y) := mul_le_mul_of_nonneg_left (hB y) (mul_nonneg h_step_8279 h_step_21260)
  have aux_sym_6145 : Integrable (fun y => (b y * conj (complexDef_197 τ y (α y))).re) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := aux_sym_10146) Q hQ _
      (Complex.continuous_re.comp_aestronglyMeasurable
        (aux_sym_4348.mul (Complex.continuous_conj.comp_aestronglyMeasurable hrm)))
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    calc |(b y * conj (complexDef_197 τ y (α y))).re| ≤ ‖b y * conj (complexDef_197 τ y (α y))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖b y‖ * ‖complexDef_197 τ y (α y)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖b y‖ * (aux_sym_10146 * ‖α y‖) := mul_le_mul_of_nonneg_left (aux_sym_9763 y hy) (norm_nonneg _)
      _ = aux_sym_10146 * (‖b y‖ * ‖α y‖) := by ring
      _ ≤ aux_sym_10146 * (1 + Q y) := mul_le_mul_of_nonneg_left (hAB y) hc3
  have aux_sym_8537 : Integrable (fun y => aux_sym_3547 φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := c1 * aux_sym_6327) Q hQ _ (h_step_9496.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, aux_eq_zero_lem_1382]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |aux_sym_3547 φ y (α y)| * Real.exp (-φ y) ≤ (c1 * ‖α y‖ ^ 2) * aux_sym_6327 :=
          mul_le_mul (h_step_47151 y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hc1 (sq_nonneg _))
      _ = c1 * aux_sym_6327 * ‖α y‖ ^ 2 := by ring
      _ ≤ c1 * aux_sym_6327 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hc1 h_step_46974)
  have aux_sym_9517 : Integrable (fun y => ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := aux_sym_4544) Q hQ _
      ((aux_sym_4348.norm.pow 2).mul h_step_7328.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc ‖b y‖ ^ 2 * Real.exp (φ y) ≤ (1 + Q y) * aux_sym_4544 :=
          mul_le_mul (hB y) (h_step_8288 y hy) (Real.exp_pos _).le (by linarith [hB y, sq_nonneg ‖b y‖])
      _ = aux_sym_4544 * (1 + Q y) := by ring
  have aux_sym_8646 : Integrable (fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y)) := by
    refine integrable_of_measurable_measure_lem (R := R) (C := aux_sym_6327) Q hQ _
      ((h_step_32944.div_const 2).aestronglyMeasurable.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.2]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (h_step_44099 y) zero_le_two)
      (Real.exp_pos _).le)]
    nlinarith [mul_le_mul_of_nonneg_left (hPb y hy) (h_step_44099 y),
      mul_le_mul_of_nonneg_right (hG y) h_step_46974, Real.exp_pos (-φ y), h_step_44099 y]
  set D : AuxStruct22 n → ℝ := fun y => aux_sym_3781 τ φ y (α y) (b y) with h_step_7547
  set Y : AuxStruct22 n → ℝ := fun y => aux_sym_3547 φ y (α y) * Real.exp (-φ y) - ‖b y‖ ^ 2 * Real.exp (φ y) -
    (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y) with h_step_47949
  have h_step_44711 : Integrable D := by
    refine (((aux_sym_7635.sub aux_sym_4725).sub aux_sym_5959).sub (aux_sym_6145.const_mul 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, h_step_7547, aux_sym_3781]
    ring
  have h_step_23325 : Integrable Y := ((aux_sym_8537.sub aux_sym_9517).sub aux_sym_8646).congr (Eventually.of_forall fun y => rfl)
  have h_step_47414 : Continuous (fun p : AuxStruct22 n × AuxStruct22 n => complexDef_197 φ p.1 p.2) :=
    continuous_of_complex_deriv_lem_5 _ ((complex_lem_292 φ hφ).continuous_fderiv (by simp))
  obtain ⟨aux_sym_6317, h_step_39693, h_step_48892⟩ := norm_le_of_continuous_lem R _ (hφ.continuous_fderiv (by simp))
  set β : AuxStruct22 n → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y + complexDef_197 φ y (α y) with h_step_28129
  have hβ : MemLp β 2 := by
    have h1 : MemLp (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y) 2 :=
      of_measurable_measure_lem_7 (R := R) (C := aux_sym_4544) b hb _
        ((Complex.continuous_ofReal.comp h_step_7328).aestronglyMeasurable.mul aux_sym_4348)
        (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (h_step_8288 y hy) (norm_nonneg _))
    have h2 : MemLp (fun y => complexDef_197 φ y (α y)) 2 :=
      of_measurable_measure_lem_7 (R := R) (C := aux_sym_6317) α hα _ (measurable_measure_of_continuous_lem (complexDef_197 φ) h_step_47414 h_step_38509)
        (fun y hy => by simp [(hR y hy).1, complexDef_197, eq_zero_of_complex_lem_143])
        (fun y hy => (aux_sym_6199.first.bound n φ y (α y) 0).1.trans
          (mul_le_mul_of_nonneg_right (h_step_48892 y hy) (norm_nonneg _)))
    exact h1.add h2
  have hα' : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hα
  have hsupp : ∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α y j = 0 ∧ ∀ k, γ j k y = 0 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hR y hy
    exact ⟨by simp [h_step_28129, h1, h2, complexDef_197, eq_zero_of_complex_lem_143], fun j => ⟨by simp [h1], fun k => h3 j k⟩⟩
  have h_step_27722 : ∀ θ, auxDef_8083 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * aux_sym_310 θ y (aux_decl_1015 j) ∧
      ∀ j k, ∫ y, γ j k y * θ y =
        -∫ y, (α y k * aux_sym_1609 θ y (aux_decl_1015 j) - α y j * aux_sym_1609 θ y (aux_decl_1015 k)) := by
    intro θ hθ
    refine ⟨integral_complex_of_norm_lem_2 aux_sym_6199 φ α b θ R hφ hα hb (fun y hy => ⟨(hR y hy).1, (hR y hy).2.1⟩) aux_sym_2075 hθ,
      fun j k => ?_⟩
    have h := h_step_40068 θ hθ j k
    rw [Measure.restrict_univ] at h
    exact h
  have step : ∀ ε > (0 : ℝ), ∫ y, D y ≤ -(ε * ∫ y, Y y) := by
    intro ε hε
    have hpos : ∀ z, 0 < τ z + ε := fun z => by linarith [h_step_31128 z]
    obtain ⟨ψ, h_step_40154⟩ : ∃ ψ : AuxStruct22 n → ℝ, ψ = fun z => φ z - Real.log (τ z + ε) := ⟨_, rfl⟩
    have hψ : ContDiff ℝ ∞ ψ := by
      rw [h_step_40154]; exact hφ.sub ((hτ.add contDiff_const).log fun z => (hpos z).ne')
    set fL : AuxStruct22 n → ℝ := fun y => aux_sym_3547 ψ y (α y) * Real.exp (-ψ y) with h_step_13454
    set aux_sym_10732 : AuxStruct22 n → ℝ := fun y => (‖β y - ∑ j, aux_sym_310 (fun z => (ψ z : ℂ)) y (aux_decl_1015 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-ψ y) with h_step_10776
    have h_step_25124 : ∫ y, fL y ≤ ∫ y, aux_sym_10732 y := hW n ψ (fun j y => α y j) β γ R hψ hα' hβ hγ hsupp h_step_27722
    have aux_sym_2202 : ∀ y, fL y - aux_sym_10732 y = D y + ε * Y y := by
      intro y
      have hsum : ∑ j, aux_sym_310 (fun z => (ψ z : ℂ)) y (aux_decl_1015 j) * α y j =
          aux_sym_310 (fun z => (ψ z : ℂ)) y (α y) := by
        rw [(aux_sym_6199.first.coords n _ y (α y)).1]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have aux_sym_4200 : Real.exp (-ψ y) = (τ y + ε) * Real.exp (-φ y) := by
        rw [h_step_40154, show -(φ y - Real.log (τ y + ε)) = Real.log (τ y + ε) + -φ y by ring,
          Real.exp_add, Real.exp_log (hpos y)]
      have h_step_25383 : aux_sym_310 (fun z => (ψ z : ℂ)) y (α y) =
          complexDef_197 φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complexDef_197 τ y (α y) := by
        rw [h_step_40154]; exact complex_log_lem_8 aux_sym_6199 φ τ ε hφ hτ hpos y (α y)
      have h_step_2902 : aux_sym_3547 ψ y (α y) = aux_sym_3547 φ y (α y) - ((τ y + ε)⁻¹ * aux_sym_3547 τ y (α y) +
          -((τ y + ε) ^ 2)⁻¹ * ‖complexDef_197 τ y (α y)‖ ^ 2) := by
        rw [h_step_40154]; exact norm_log_lem_2 aux_sym_6199 φ τ ε hφ hτ hpos y (α y)
      have h_step_10423 : β y - (complexDef_197 φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complexDef_197 τ y (α y)) =
          ((Real.exp (φ y) : ℝ) : ℂ) * b y + (((τ y + ε)⁻¹ : ℝ) : ℂ) * complexDef_197 τ y (α y) := by
        simp only [h_step_28129]; ring
      have hPQ : Real.exp (-φ y) * Real.exp (φ y) = 1 := by rw [← Real.exp_add]; simp
      have hΓ : τ y * (∑ j, ∑ k, ‖γ j k y‖ ^ 2) = 0 := by
        by_cases h : τ y = 0
        · rw [h, zero_mul]
        · simp [h_step_17397 y h]
      simp only [h_step_13454, h_step_10776]
      rw [hsum, h_step_25383, h_step_10423, h_step_2902, aux_sym_4200]
      exact aux_sym_299 (τ y) ε (aux_sym_3547 φ y (α y)) (aux_sym_3547 τ y (α y)) (Real.exp (-φ y)) (Real.exp (φ y))
        (∑ j, ∑ k, ‖γ j k y‖ ^ 2) (b y) (complexDef_197 τ y (α y)) (hpos y).ne' hPQ hΓ
    have h_step_5535 := deriv_continuous_lem ψ hψ
    have h_step_20513 : Continuous (fun y => Real.exp (-ψ y)) := Real.continuous_exp.comp hψ.continuous.neg
    obtain ⟨d1, aux_sym_1538, h_step_47959⟩ := norm_le_of_continuous_lem R _ h_step_5535
    obtain ⟨d2, aux_sym_5488, h_step_54728⟩ := norm_le_of_continuous_lem R _ h_step_20513
    have h_step_29554 : Integrable fL := by
      refine integrable_of_measurable_measure_lem (R := R) (C := d1 * d2) Q hQ _
        ((measurable_measure_of_continuous_lem (aux_sym_3547 ψ) (continuous_of_deriv_lem ψ h_step_5535) h_step_38509).mul h_step_20513.aestronglyMeasurable)
        (fun y hy => by simp [h_step_13454, (hR y hy).1, aux_eq_zero_lem_1382]) (fun y hy => ?_)
      simp only [h_step_13454]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |aux_sym_3547 ψ y (α y)| ≤ d1 * ‖α y‖ ^ 2 := (aux_sym_6199.second.fld_149 n ψ ψ y (α y)).1.trans
        (mul_le_mul_of_nonneg_right (h_step_47959 y hy) (sq_nonneg _))
      have h2 : Real.exp (-ψ y) ≤ d2 := by
        have := h_step_54728 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      calc |aux_sym_3547 ψ y (α y)| * Real.exp (-ψ y) ≤ (d1 * ‖α y‖ ^ 2) * d2 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg aux_sym_1538 (sq_nonneg _))
        _ = d1 * d2 * ‖α y‖ ^ 2 := by ring
        _ ≤ d1 * d2 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg aux_sym_1538 aux_sym_5488)
    have hfR : Integrable aux_sym_10732 := by
      refine (h_step_29554.sub (h_step_44711.add (h_step_23325.const_mul ε))).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [aux_sym_2202 y]
    have e1 : ∫ y, D y = ∫ y, ((fL y - aux_sym_10732 y) - ε * Y y) :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only; linarith [aux_sym_2202 y])
    have e2 := integral_sub (h_step_29554.sub hfR) (h_step_23325.const_mul ε)
    have aux_sym_7858 := integral_sub h_step_29554 hfR
    try simp only [Pi.sub_apply] at e2
    rw [e1, e2, aux_sym_7858, integral_const_mul]
    linarith
  refine ⟨h_step_44711, ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hq : 0 < |∫ y, Y y| + 1 := by positivity
  have h1 := step (δ / (|∫ y, Y y| + 1)) (by positivity)
  have h2 : -(δ / (|∫ y, Y y| + 1) * ∫ y, Y y) ≤ δ := by
    rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Y y)) hδ.le]
  linarith

end AuxNs4856

theorem AuxNs4856 : auxDef_4080 := by
  exact AuxNs4856.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
