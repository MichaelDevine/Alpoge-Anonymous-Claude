import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs740.TensorLiouvilleNs126

def contDef_62 (p q : ℂ) : ℂ →L[ℝ] ℂ := p • ContinuousLinearMap.id ℝ ℂ + q • (conjCLE : ℂ →L[ℝ] ℂ)

theorem tensor_liouville_eq_lem_284 (p q h : ℂ) : contDef_62 p q h = p * h + q * (starRingEnd ℂ) h := by
  simp [contDef_62]

theorem tensor_liouville_eq_lem_376 (p q p' q' : ℂ) : contDef_62 p q + contDef_62 p' q' = contDef_62 (p + p') (q + q') := by
  ext1 h; simp only [add_apply, tensor_liouville_eq_lem_284]; ring

theorem tensor_liouville_eq_lem_230 (c p q : ℂ) : c • contDef_62 p q = contDef_62 (c * p) (c * q) := by
  ext1 h; simp only [smul_apply, tensor_liouville_eq_lem_284, smul_eq_mul]; ring

theorem deriv_eq_lem_816 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (contDef_62 p q) z) : Arithmetic2.Hyperbolic.derivDef_8 f z 1 = p := by
  simp only [Arithmetic2.Hyperbolic.derivDef_8, h.fderiv, tensor_liouville_eq_lem_284, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem has_deriv_deriv_eq_lem_6 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (contDef_62 p q) z) : Arithmetic2.Hyperbolic.derivDef_32 f z 1 = q := by
  simp only [Arithmetic2.Hyperbolic.derivDef_32, h.fderiv, tensor_liouville_eq_lem_284, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem tensor_liouville_prop_of_has_deriv_lem {g : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt g d z) :
    HasFDerivAt g (contDef_62 d 0) z := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext1 k; simp [tensor_liouville_eq_lem_284, mul_comm]

theorem tensor_liouville_eq_lem_282 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (contDef_62 p q) z) :
    HasFDerivAt (fun t => (starRingEnd ℂ) (f t)) (contDef_62 ((starRingEnd ℂ) q) ((starRingEnd ℂ) p)) z := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h).congr_fderiv ?_
  ext1 k; simp [tensor_liouville_eq_lem_284]; ring

theorem tensor_liouville_eq_lem_492 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (contDef_62 p q) z)
    (hg : HasFDerivAt g (contDef_62 p' q') z) :
    HasFDerivAt (fun t => f t * g t) (contDef_62 (p * g z + f z * p') (q * g z + f z * q')) z := by
  refine (hf.mul hg).congr_fderiv ?_
  ext1 k; simp only [add_apply, smul_apply, tensor_liouville_eq_lem_284, smul_eq_mul]; ring

theorem tensor_liouville_eq_of_has_deriv_lem_2 {g f : ℂ → ℂ} {d p q z : ℂ} (hg : HasDerivAt g d (f z)) (hf : HasFDerivAt f (contDef_62 p q) z) :
    HasFDerivAt (fun t => g (f t)) (contDef_62 (d * p) (d * q)) z := by
  refine ((tensor_liouville_prop_of_has_deriv_lem hg).comp z hf).congr_fderiv ?_
  ext1 k; simp only [ContinuousLinearMap.comp_apply, tensor_liouville_eq_lem_284, zero_mul, add_zero]; ring

theorem sum_mem_lem_1746 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {p q : ι → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (contDef_62 (p i) (q i)) z) :
    HasFDerivAt (fun t => ∑ i ∈ s, f i t) (contDef_62 (∑ i ∈ s, p i) (∑ i ∈ s, q i)) z := by
  refine (HasFDerivAt.fun_sum h).congr_fderiv ?_
  ext1 k; simp only [sum_apply, tensor_liouville_eq_lem_284, Finset.sum_add_distrib, Finset.sum_mul]

theorem deriv_eq_of_diff_lem_80 {N : ℕ} {U Y : ℂ → Space2 N} {z : ℂ} (hU : DifferentiableAt ℂ U z)
    (hY : DifferentiableAt ℂ Y z) :
    HasFDerivAt (fun t => star (U t) ⬝ᵥ Y t)
      (contDef_62 (star (U z) ⬝ᵥ deriv Y z) (star (deriv U z) ⬝ᵥ Y z)) z := by
  have hU' := hasDerivAt_pi.1 hU.hasDerivAt
  have hY' := hasDerivAt_pi.1 hY.hasDerivAt
  have := sum_mem_lem_1746 Finset.univ (f := fun i t => (starRingEnd ℂ) (U t i) * Y t i)
    (fun i _ => tensor_liouville_eq_lem_492 (tensor_liouville_eq_lem_282 (tensor_liouville_prop_of_has_deriv_lem (hU' i)))
      (tensor_liouville_prop_of_has_deriv_lem (hY' i)))
  convert this using 2 <;> simp [dotProduct, mul_comm]

theorem tensor_liouville_eq_lem_708 {F : ℂ → ℝ} {p q t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (contDef_62 p q) t) :
    q = (starRingEnd ℂ) p := by
  have h1 : HasFDerivAt (fun s => ((F s : ℂ)).im) (Complex.imCLM.comp (contDef_62 p q)) t :=
    Complex.imCLM.hasFDerivAt.comp t h
  have h2 : HasFDerivAt (fun s => ((F s : ℂ)).im) (0 : ℂ →L[ℝ] ℝ) t := by
    simp only [Complex.ofReal_im]; exact hasFDerivAt_const 0 t
  have h3 := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h3
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h3
  simp [tensor_liouville_eq_lem_284] at e1 e2
  apply Complex.ext <;> simp <;> linarith

def tensorLiouvilleDef_4 : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • (Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM)

theorem tensor_liouville_eventually_lem_58 (w h : ℂ) : tensorLiouvilleDef_4 w h = 2 * (w * h).re := by
  simp [tensorLiouvilleDef_4]

theorem tensor_liouville_eq_lem_908 {F : ℂ → ℝ} {p : ℂ → ℂ} {p₁ q₁ z : ℂ}
    (hF : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (F s : ℂ)) (contDef_62 (p t) ((starRingEnd ℂ) (p t))) t)
    (hp : HasFDerivAt p (contDef_62 p₁ q₁) z) : Arithmetic2.Hyperbolic.derivDef_60 F z 1 = q₁.re := by
  have hd : fderiv ℝ F =ᶠ[𝓝 z] fun t => tensorLiouvilleDef_4 (p t) := by
    filter_upwards [hF] with t ht
    have h1 : HasFDerivAt (fun s => ((F s : ℂ)).re) (Complex.reCLM.comp (contDef_62 (p t) ((starRingEnd ℂ) (p t)))) t :=
      Complex.reCLM.hasFDerivAt.comp t ht
    simp only [Complex.ofReal_re] at h1
    rw [h1.fderiv]
    ext1 h; simp [tensor_liouville_eq_lem_284, tensor_liouville_eventually_lem_58]; ring
  have h2 : HasFDerivAt (fun t => tensorLiouvilleDef_4 (p t)) (tensorLiouvilleDef_4.comp (contDef_62 p₁ q₁)) z :=
    tensorLiouvilleDef_4.hasFDerivAt.comp z hp
  have h3 := (h2.congr_of_eventuallyEq hd).fderiv
  simp only [Arithmetic2.Hyperbolic.derivDef_60, h3, ContinuousLinearMap.comp_apply, tensor_liouville_eventually_lem_58, tensor_liouville_eq_lem_284,
    smul_eq_mul, mul_one, map_one, Complex.conj_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im]
  ring

theorem tensor_liouville_eq_lem_412 {N : ℕ} (v : Space2 N) : ((Arithmetic2.Hyperbolic.matrixNormSumDef v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [Arithmetic2.Hyperbolic.matrixNormSumDef, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem tensor_liouville_eq_lem_178 {N : ℕ} (u w : Space2 N) : (starRingEnd ℂ) (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
  simp [dotProduct, map_sum, mul_comm]

theorem tensor_liouville_eq_lem_78 {N : ℕ} (y V : Space2 N) : ((Arithmetic2.Hyperbolic.matrixNormDef y V : ℝ) : ℂ) =
    ((star y ⬝ᵥ y) * (star V ⬝ᵥ V) - (star y ⬝ᵥ V) * (star V ⬝ᵥ y)) / (star y ⬝ᵥ y) ^ 2 := by
  simp only [Arithmetic2.Hyperbolic.matrixNormDef, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    tensor_liouville_eq_lem_412]
  rw [← Complex.conj_mul', tensor_liouville_eq_lem_178]; ring

theorem tensor_liouville_eq_lem_272 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (contDef_62 p q) z)
    (hg : HasFDerivAt g (contDef_62 p' q') z) :
    HasFDerivAt (fun t => f t - g t) (contDef_62 (p - p') (q - q')) z := by
  refine (hf.sub hg).congr_fderiv ?_
  ext1 k; simp only [sub_apply, tensor_liouville_eq_lem_284]; ring

theorem tensor_liouville_eq_lem_4 {f : ℂ → ℂ} {p q z : ℂ} (hf : HasFDerivAt f (contDef_62 p q) z) (h0 : f z ≠ 0) :
    HasFDerivAt (fun t => (f t)⁻¹) (contDef_62 (-(f z ^ 2)⁻¹ * p) (-(f z ^ 2)⁻¹ * q)) z :=
  tensor_liouville_eq_of_has_deriv_lem_2 (hasDerivAt_inv h0) hf

def derivDef_2 {N : ℕ} (U Y : ℂ → Space2 N) (t : ℂ) : ℂ := star (U t) ⬝ᵥ Y t

theorem deriv_prop_lem_10 {N : ℕ} {U Y : ℂ → Space2 N} {t : ℂ} (hU : AnalyticAt ℂ U t) (hY : AnalyticAt ℂ Y t) :
    HasFDerivAt (derivDef_2 U Y) (contDef_62 (derivDef_2 U (deriv Y) t) (derivDef_2 (deriv U) Y t)) t :=
  deriv_eq_of_diff_lem_80 hU.differentiableAt hY.differentiableAt

theorem tensor_liouville_lt_lem_26 {N : ℕ} {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 < Arithmetic2.Hyperbolic.matrixNormSumDef v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
  have : 0 < ‖v i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

theorem tensor_liouville_ne_zero_lem_28 {N : ℕ} {X : ℂ → Space2 N} {t : ℂ} (h : X t ≠ 0) : derivDef_2 X X t ≠ 0 := by
  rw [derivDef_2, ← tensor_liouville_eq_lem_412]; exact_mod_cast (tensor_liouville_lt_lem_26 h).ne'

theorem tensor_liouville_eq_lem_768 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (contDef_62 p q) z)
    (hg : HasFDerivAt g (contDef_62 p' q') z) :
    HasFDerivAt (fun t => f t + g t) (contDef_62 (p + p') (q + q')) z := by
  refine (hf.add hg).congr_fderiv ?_
  exact tensor_liouville_eq_lem_376 p q p' q'

theorem deriv_eq_lem_442 (c z : ℂ) : HasFDerivAt (fun _ : ℂ => c) (contDef_62 0 0) z := by
  refine (hasFDerivAt_const c z).congr_fderiv ?_
  ext1 k; simp [tensor_liouville_eq_lem_284]

theorem tensor_liouville_eq_lem_680 {F : ℂ → ℝ} {p q r t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (contDef_62 p q) t)
    (hr : p = r) : HasFDerivAt (fun s => (F s : ℂ)) (contDef_62 r ((starRingEnd ℂ) r)) t := by
  rw [← hr, ← tensor_liouville_eq_lem_708 h]; exact h

theorem polynomial_rings_le_lem_1180 {N : ℕ} (v : Space2 N) : 0 ≤ Arithmetic2.Hyperbolic.matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_sum_le_lem_128 {N : ℕ} (u w : Space2 N) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ Arithmetic2.Hyperbolic.matrixNormSumDef u * Arithmetic2.Hyperbolic.matrixNormSumDef w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)
  have e1 : (inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)) = star u ⬝ᵥ w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ v : Space2 N, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 = Arithmetic2.Hyperbolic.matrixNormSumDef v := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e1] at h
  calc ‖star u ⬝ᵥ w‖ ^ 2 ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin N))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, e2, e2]

open Arithmetic2.Hyperbolic in
theorem deriv_norm_eq_lem {N : ℕ} (X V : ℂ → Space2 N) (a : ℂ → ℂ) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (h_step_hyp_61424 : X z ≠ 0) :
    (matrixNormSumDef (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / matrixNormSumDef (X z)) • deriv X z) -
      matrixNormDef (X z) (V z) * matrixNormSumDef (deriv X z)) / matrixNormSumDef (X z) =
    ‖derivDef_8 (fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t)) z 1 - deriv a z‖ ^ 2 +
      derivDef_60 (fun t => matrixNormDef (X t) (V t)) z 1 +
      ‖derivDef_32 (fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t)) z 1‖ ^ 2 +
      2 * (derivDef_8 (fun t => (matrixNormDef (X t) (V t) : ℂ)) z 1 * derivDef_32 (fun t => (Real.log (matrixNormSumDef (X t)) : ℂ)) z 1).re := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (matrixNormSumDef (X t) : ℂ)) = fun t => derivDef_2 X V t * (derivDef_2 X X t)⁻¹ := by
    funext t; rw [tensor_liouville_eq_lem_412, div_eq_mul_inv]; rfl
  have h_lt_hyp_894 := tensor_liouville_ne_zero_lem_28 h_step_hyp_61424
  have hρ := deriv_prop_lem_10 hX hX
  have hi := tensor_liouville_eq_lem_4 hρ h_lt_hyp_894
  have h_eq_hyp_4996 := tensor_liouville_eq_lem_492 (deriv_prop_lem_10 hX hV) hi
  rw [hP, deriv_eq_lem_816 h_eq_hyp_4996, has_deriv_deriv_eq_lem_6 h_eq_hyp_4996]
  have hL : (fun t => ((Real.log (matrixNormSumDef (X t)) : ℝ) : ℂ)) = fun t => Complex.log (derivDef_2 X X t) := by
    funext t; rw [Complex.ofReal_log (polynomial_rings_le_lem_1180 _), tensor_liouville_eq_lem_412]; rfl
  have h_mem_hyp_1360 : derivDef_2 X X z ∈ Complex.slitPlane := by
    rw [derivDef_2, ← tensor_liouville_eq_lem_412]; exact Complex.ofReal_mem_slitPlane.2 (tensor_liouville_lt_lem_26 h_step_hyp_61424)
  have h_eq_hyp_5348 := tensor_liouville_eq_of_has_deriv_lem_2 (Complex.hasDerivAt_log h_mem_hyp_1360) hρ
  rw [hL, has_deriv_deriv_eq_lem_6 h_eq_hyp_5348]
  set polynomial_rings_eq_lem_4284 : ℂ → ℂ := fun t => ((derivDef_2 X (deriv X) t * derivDef_2 V V t + derivDef_2 X X t * derivDef_2 V (deriv V) t -
      derivDef_2 X (deriv V) t * derivDef_2 V X t - derivDef_2 X V t * derivDef_2 V (deriv X) t) * derivDef_2 X X t -
      2 * (derivDef_2 X X t * derivDef_2 V V t - derivDef_2 X V t * derivDef_2 V X t) * derivDef_2 X (deriv X) t) *
      ((derivDef_2 X X t)⁻¹ * (derivDef_2 X X t)⁻¹ * (derivDef_2 X X t)⁻¹) with h_step_hyp_43114
  have h_eq_hyp_8116 : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (matrixNormDef (X s) (V s) : ℂ))
      (contDef_62 (polynomial_rings_eq_lem_4284 t) ((starRingEnd ℂ) (polynomial_rings_eq_lem_4284 t))) t := by
    filter_upwards [hX.eventually_analyticAt, hV.eventually_analyticAt,
      hX.continuousAt.eventually_ne h_step_hyp_61424] with t h_step_hyp_11428 h_ne_hyp_236 h_step_hyp_52934
    have h_eq_hyp_380 := tensor_liouville_ne_zero_lem_28 h_step_hyp_52934
    have h_eq_hyp_5982 := deriv_prop_lem_10 h_step_hyp_11428 h_step_hyp_11428
    have core_arithmetic_le_of_exp_norm_lem := tensor_liouville_eq_lem_4 h_eq_hyp_5982 h_eq_hyp_380
    have h := tensor_liouville_eq_lem_492 (tensor_liouville_eq_lem_272 (tensor_liouville_eq_lem_492 h_eq_hyp_5982 (deriv_prop_lem_10 h_ne_hyp_236 h_ne_hyp_236))
      (tensor_liouville_eq_lem_492 (deriv_prop_lem_10 h_step_hyp_11428 h_ne_hyp_236) (deriv_prop_lem_10 h_ne_hyp_236 h_step_hyp_11428))) (tensor_liouville_eq_lem_492 core_arithmetic_le_of_exp_norm_lem core_arithmetic_le_of_exp_norm_lem)
    have h_eq_hyp_9734 : (fun s => (matrixNormDef (X s) (V s) : ℂ)) = fun s => (derivDef_2 X X s * derivDef_2 V V s -
        derivDef_2 X V s * derivDef_2 V X s) * ((derivDef_2 X X s)⁻¹ * (derivDef_2 X X s)⁻¹) := by
      funext s; rw [tensor_liouville_eq_lem_78, div_eq_mul_inv, pow_two, mul_inv]; rfl
    rw [← h_eq_hyp_9734] at h
    refine tensor_liouville_eq_lem_680 h ?_
    simp only [h_step_hyp_43114]
    field_simp
    ring
  have h_step_hyp_58456 : HasFDerivAt polynomial_rings_eq_lem_4284 _ z :=
    tensor_liouville_eq_lem_492 (tensor_liouville_eq_lem_272 (tensor_liouville_eq_lem_492 (tensor_liouville_eq_lem_272 (tensor_liouville_eq_lem_272 (tensor_liouville_eq_lem_768
      (tensor_liouville_eq_lem_492 (deriv_prop_lem_10 hX hX.deriv) (deriv_prop_lem_10 hV hV))
      (tensor_liouville_eq_lem_492 hρ (deriv_prop_lem_10 hV hV.deriv)))
      (tensor_liouville_eq_lem_492 (deriv_prop_lem_10 hX hV.deriv) (deriv_prop_lem_10 hV hX)))
      (tensor_liouville_eq_lem_492 (deriv_prop_lem_10 hX hV) (deriv_prop_lem_10 hV hX.deriv))) hρ)
      (tensor_liouville_eq_lem_492 (tensor_liouville_eq_lem_492 (deriv_eq_lem_442 2 z) (tensor_liouville_eq_lem_272
        (tensor_liouville_eq_lem_492 hρ (deriv_prop_lem_10 hV hV))
        (tensor_liouville_eq_lem_492 (deriv_prop_lem_10 hX hV) (deriv_prop_lem_10 hV hX))))
        (deriv_prop_lem_10 hX hX.deriv)))
      (tensor_liouville_eq_lem_492 (tensor_liouville_eq_lem_492 hi hi) hi)
  rw [tensor_liouville_eq_lem_908 h_eq_hyp_8116 h_step_hyp_58456, deriv_eq_lem_816 h_eq_hyp_8116.self_of_nhds]
  have h_step_hyp_18518 : ∀ (L : ℝ) (E : ℂ), (L : ℂ) = E → L = E.re := fun L E h => by rw [← h, Complex.ofReal_re]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re := fun w => by rw [Complex.mul_conj']; norm_cast
  have h2 : ∀ w : ℂ, 2 * w.re = (w + (starRingEnd ℂ) w).re := fun w => by rw [Complex.add_conj]; simp
  have h4 : ∀ a b c d : ℂ, a.re + b.re + c.re + d.re = (a + b + c + d).re := fun a b c d => by simp
  rw [hn, hn, h2, h4]
  apply h_step_hyp_18518
  push_cast [tensor_liouville_eq_lem_412, tensor_liouville_eq_lem_78]
  simp only [h_step_hyp_43114, derivDef_2, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, map_sub, map_add, map_mul, map_neg, map_inv₀, map_div₀, map_pow, map_ofNat, tensor_liouville_eq_lem_178,
    Complex.star_def, zero_mul, zero_add]
  have h0 : star (X z) ⬝ᵥ X z ≠ 0 := h_lt_hyp_894
  field_simp
  ring

open Arithmetic2.Hyperbolic in
theorem deriv_norm_le_lem_4 {N : ℕ} (X V : ℂ → Space2 N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (h_step_hyp_61424 : X z ≠ 0) :
    ‖derivDef_32 (fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t)) z 1‖ ^ 2 ≤ matrixNormDef (X z) (deriv X z) * matrixNormDef (X z) (V z) := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (matrixNormSumDef (X t) : ℂ)) = fun t => derivDef_2 X V t * (derivDef_2 X X t)⁻¹ := by
    funext t; rw [tensor_liouville_eq_lem_412, div_eq_mul_inv]; rfl
  have h_lt_hyp_894 := tensor_liouville_ne_zero_lem_28 h_step_hyp_61424
  have h_eq_hyp_4996 := tensor_liouville_eq_lem_492 (deriv_prop_lem_10 hX hV) (tensor_liouville_eq_lem_4 (deriv_prop_lem_10 hX hX) h_lt_hyp_894)
  rw [hP, has_deriv_deriv_eq_lem_6 h_eq_hyp_4996]
  have hr : 0 < matrixNormSumDef (X z) := tensor_liouville_lt_lem_26 h_step_hyp_61424
  have hρ : star (X z) ⬝ᵥ X z ≠ 0 := h_lt_hyp_894
  set u := deriv X z - (star (X z) ⬝ᵥ deriv X z / star (X z) ⬝ᵥ X z) • X z with hu
  set w := V z - (star (X z) ⬝ᵥ V z / star (X z) ⬝ᵥ X z) • X z with hw
  set q := derivDef_2 (deriv X) V z * (derivDef_2 X X z)⁻¹ +
    derivDef_2 X V z * (-(derivDef_2 X X z ^ 2)⁻¹ * derivDef_2 (deriv X) X z) with hq
  have c1 : q * (matrixNormSumDef (X z) : ℂ) = star u ⬝ᵥ w := by
    simp only [hq, hu, hw, derivDef_2, tensor_liouville_eq_lem_412, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, tensor_liouville_eq_lem_178, Complex.star_def]
    field_simp
    ring
  have c2 : ((matrixNormDef (X z) (deriv X z) * matrixNormSumDef (X z) : ℝ) : ℂ) = ((matrixNormSumDef u : ℝ) : ℂ) := by
    push_cast [tensor_liouville_eq_lem_412, tensor_liouville_eq_lem_78]
    simp only [hu, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, tensor_liouville_eq_lem_178, Complex.star_def]
    field_simp
    ring
  have matrix_linear_eq_lem_12938 : ((matrixNormDef (X z) (V z) * matrixNormSumDef (X z) : ℝ) : ℂ) = ((matrixNormSumDef w : ℝ) : ℂ) := by
    push_cast [tensor_liouville_eq_lem_412, tensor_liouville_eq_lem_78]
    simp only [hw, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, tensor_liouville_eq_lem_178, Complex.star_def]
    field_simp
    ring
  have linear_recurrence_eq_lem_486 : ‖q‖ * matrixNormSumDef (X z) = ‖star u ⬝ᵥ w‖ := by
    rw [← c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have linear_recurrence_eq_lem_500 : matrixNormDef (X z) (deriv X z) * matrixNormSumDef (X z) = matrixNormSumDef u := by exact_mod_cast c2
  have linear_recurrence_eq_lem_320 : matrixNormDef (X z) (V z) * matrixNormSumDef (X z) = matrixNormSumDef w := by exact_mod_cast matrix_linear_eq_lem_12938
  have cs := norm_sum_le_lem_128 u w
  rw [← linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_500, ← linear_recurrence_eq_lem_320] at cs
  have h5 : ‖q‖ ^ 2 * matrixNormSumDef (X z) ^ 2 ≤ (matrixNormDef (X z) (deriv X z) * matrixNormDef (X z) (V z)) * matrixNormSumDef (X z) ^ 2 := by
    nlinarith [cs]
  exact le_of_mul_le_mul_right h5 (by positivity)

end Arithmetic2.Hyperbolic.ConvexMeasureNs740.TensorLiouvilleNs126
