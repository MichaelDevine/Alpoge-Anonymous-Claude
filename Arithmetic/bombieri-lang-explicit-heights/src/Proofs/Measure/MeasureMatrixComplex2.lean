import Proofs.General.AuxLemmas407

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs2367.MeasureMatrixNs30

def complexDef_606 (p q : ℂ) : ℂ →L[ℝ] ℂ := p • ContinuousLinearMap.id ℝ ℂ + q • (conjCLE : ℂ →L[ℝ] ℂ)

theorem complex_eq_lem_245 (p q h : ℂ) : complexDef_606 p q h = p * h + q * (starRingEnd ℂ) h := by
  simp [complexDef_606]

theorem eq_of_complex_lem_426 (p q p' q' : ℂ) : complexDef_606 p q + complexDef_606 p' q' = complexDef_606 (p + p') (q + q') := by
  ext1 h; simp only [add_apply, complex_eq_lem_245]; ring

theorem eq_of_complex_lem_249 (c p q : ℂ) : c • complexDef_606 p q = complexDef_606 (c * p) (c * q) := by
  ext1 h; simp only [smul_apply, complex_eq_lem_245, smul_eq_mul]; ring

theorem aux_eq_lem_15258 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complexDef_606 p q) z) : aux_sym_5167.AuxNs5459.aux_sym_310 f z 1 = p := by
  simp only [aux_sym_5167.AuxNs5459.aux_sym_310, h.fderiv, complex_eq_lem_245, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem eq_of_complex_lem_239 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complexDef_606 p q) z) : aux_sym_5167.AuxNs5459.aux_sym_1609 f z 1 = q := by
  simp only [aux_sym_5167.AuxNs5459.aux_sym_1609, h.fderiv, complex_eq_lem_245, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem deriv_of_complex_lem_42 {g : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt g d z) :
    HasFDerivAt g (complexDef_606 d 0) z := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext1 k; simp [complex_eq_lem_245, mul_comm]

theorem complex_deriv_lem_63 {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complexDef_606 p q) z) :
    HasFDerivAt (fun t => (starRingEnd ℂ) (f t)) (complexDef_606 ((starRingEnd ℂ) q) ((starRingEnd ℂ) p)) z := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h).congr_fderiv ?_
  ext1 k; simp [complex_eq_lem_245]; ring

theorem deriv_of_complex_lem_24 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complexDef_606 p q) z)
    (hg : HasFDerivAt g (complexDef_606 p' q') z) :
    HasFDerivAt (fun t => f t * g t) (complexDef_606 (p * g z + f z * p') (q * g z + f z * q')) z := by
  refine (hf.mul hg).congr_fderiv ?_
  ext1 k; simp only [add_apply, smul_apply, complex_eq_lem_245, smul_eq_mul]; ring

theorem deriv_of_complex_lem_28 {g f : ℂ → ℂ} {d p q z : ℂ} (hg : HasDerivAt g d (f z)) (hf : HasFDerivAt f (complexDef_606 p q) z) :
    HasFDerivAt (fun t => g (f t)) (complexDef_606 (d * p) (d * q)) z := by
  refine ((deriv_of_complex_lem_42 hg).comp z hf).congr_fderiv ?_
  ext1 k; simp only [ContinuousLinearMap.comp_apply, complex_eq_lem_245, zero_mul, add_zero]; ring

theorem deriv_sum_mem_of_complex_lem_3 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {p q : ι → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (complexDef_606 (p i) (q i)) z) :
    HasFDerivAt (fun t => ∑ i ∈ s, f i t) (complexDef_606 (∑ i ∈ s, p i) (∑ i ∈ s, q i)) z := by
  refine (HasFDerivAt.fun_sum h).congr_fderiv ?_
  ext1 k; simp only [sum_apply, complex_eq_lem_245, Finset.sum_add_distrib, Finset.sum_mul]

theorem deriv_of_complex_lem_35 {N : ℕ} {U Y : ℂ → AuxStruct22 N} {z : ℂ} (hU : DifferentiableAt ℂ U z)
    (hY : DifferentiableAt ℂ Y z) :
    HasFDerivAt (fun t => star (U t) ⬝ᵥ Y t)
      (complexDef_606 (star (U z) ⬝ᵥ deriv Y z) (star (deriv U z) ⬝ᵥ Y z)) z := by
  have hU' := hasDerivAt_pi.1 hU.hasDerivAt
  have hY' := hasDerivAt_pi.1 hY.hasDerivAt
  have := deriv_sum_mem_of_complex_lem_3 Finset.univ (f := fun i t => (starRingEnd ℂ) (U t i) * Y t i)
    (fun i _ => deriv_of_complex_lem_24 (complex_deriv_lem_63 (deriv_of_complex_lem_42 (hU' i)))
      (deriv_of_complex_lem_42 (hY' i)))
  convert this using 2 <;> simp [dotProduct, mul_comm]

theorem complex_eq_of_deriv_lem_3 {F : ℂ → ℝ} {p q t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (complexDef_606 p q) t) :
    q = (starRingEnd ℂ) p := by
  have h1 : HasFDerivAt (fun s => ((F s : ℂ)).im) (Complex.imCLM.comp (complexDef_606 p q)) t :=
    Complex.imCLM.hasFDerivAt.comp t h
  have h2 : HasFDerivAt (fun s => ((F s : ℂ)).im) (0 : ℂ →L[ℝ] ℝ) t := by
    simp only [Complex.ofReal_im]; exact hasFDerivAt_const 0 t
  have h3 := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h3
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h3
  simp [complex_eq_lem_245] at e1 e2
  apply Complex.ext <;> simp <;> linarith

def auxDef_90 : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • (Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM)

theorem eq_of_complex_lem_653 (w h : ℂ) : auxDef_90 w h = 2 * (w * h).re := by
  simp [auxDef_90]

theorem eq_of_complex_deriv_lem_28 {F : ℂ → ℝ} {p : ℂ → ℂ} {p₁ q₁ z : ℂ}
    (hF : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (F s : ℂ)) (complexDef_606 (p t) ((starRingEnd ℂ) (p t))) t)
    (hp : HasFDerivAt p (complexDef_606 p₁ q₁) z) : aux_sym_5167.AuxNs5459.aux_sym_3547 F z 1 = q₁.re := by
  have hd : fderiv ℝ F =ᶠ[𝓝 z] fun t => auxDef_90 (p t) := by
    filter_upwards [hF] with t ht
    have h1 : HasFDerivAt (fun s => ((F s : ℂ)).re) (Complex.reCLM.comp (complexDef_606 (p t) ((starRingEnd ℂ) (p t)))) t :=
      Complex.reCLM.hasFDerivAt.comp t ht
    simp only [Complex.ofReal_re] at h1
    rw [h1.fderiv]
    ext1 h; simp [complex_eq_lem_245, eq_of_complex_lem_653]; ring
  have h2 : HasFDerivAt (fun t => auxDef_90 (p t)) (auxDef_90.comp (complexDef_606 p₁ q₁)) z :=
    auxDef_90.hasFDerivAt.comp z hp
  have h3 := (h2.congr_of_eventuallyEq hd).fderiv
  simp only [aux_sym_5167.AuxNs5459.aux_sym_3547, h3, ContinuousLinearMap.comp_apply, eq_of_complex_lem_653, complex_eq_lem_245,
    smul_eq_mul, mul_one, map_one, Complex.conj_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im]
  ring

theorem aux_eq_lem_7042 {N : ℕ} (v : AuxStruct22 N) : ((aux_sym_5167.AuxNs5459.aux_sym_1914 v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [aux_sym_5167.AuxNs5459.aux_sym_1914, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem complex_eq_lem_140 {N : ℕ} (u w : AuxStruct22 N) : (starRingEnd ℂ) (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
  simp [dotProduct, map_sum, mul_comm]

theorem complex_lem_21 {N : ℕ} (y V : AuxStruct22 N) : ((aux_sym_5167.AuxNs5459.aux_decl_566 y V : ℝ) : ℂ) =
    ((star y ⬝ᵥ y) * (star V ⬝ᵥ V) - (star y ⬝ᵥ V) * (star V ⬝ᵥ y)) / (star y ⬝ᵥ y) ^ 2 := by
  simp only [aux_sym_5167.AuxNs5459.aux_decl_566, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    aux_eq_lem_7042]
  rw [← Complex.conj_mul', complex_eq_lem_140]; ring

theorem deriv_of_complex_lem_12 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complexDef_606 p q) z)
    (hg : HasFDerivAt g (complexDef_606 p' q') z) :
    HasFDerivAt (fun t => f t - g t) (complexDef_606 (p - p') (q - q')) z := by
  refine (hf.sub hg).congr_fderiv ?_
  ext1 k; simp only [sub_apply, complex_eq_lem_245]; ring

theorem deriv_of_complex_lem {f : ℂ → ℂ} {p q z : ℂ} (hf : HasFDerivAt f (complexDef_606 p q) z) (h0 : f z ≠ 0) :
    HasFDerivAt (fun t => (f t)⁻¹) (complexDef_606 (-(f z ^ 2)⁻¹ * p) (-(f z ^ 2)⁻¹ * q)) z :=
  deriv_of_complex_lem_28 (hasDerivAt_inv h0) hf

def aux_sym_71 {N : ℕ} (U Y : ℂ → AuxStruct22 N) (t : ℂ) : ℂ := star (U t) ⬝ᵥ Y t

theorem deriv_of_complex_analytic_lem_3 {N : ℕ} {U Y : ℂ → AuxStruct22 N} {t : ℂ} (hU : AnalyticAt ℂ U t) (hY : AnalyticAt ℂ Y t) :
    HasFDerivAt (aux_sym_71 U Y) (complexDef_606 (aux_sym_71 U (deriv Y) t) (aux_sym_71 (deriv U) Y t)) t :=
  deriv_of_complex_lem_35 hU.differentiableAt hY.differentiableAt

theorem aux_lt_lem_788 {N : ℕ} {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : 0 < aux_sym_5167.AuxNs5459.aux_sym_1914 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 aux_sym_6589
  have : 0 < ‖v i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

theorem ne_zero_of_complex_lem_72 {N : ℕ} {X : ℂ → AuxStruct22 N} {t : ℂ} (h : X t ≠ 0) : aux_sym_71 X X t ≠ 0 := by
  rw [aux_sym_71, ← aux_eq_lem_7042]; exact_mod_cast (aux_lt_lem_788 h).ne'

theorem deriv_of_complex_lem_37 {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complexDef_606 p q) z)
    (hg : HasFDerivAt g (complexDef_606 p' q') z) :
    HasFDerivAt (fun t => f t + g t) (complexDef_606 (p + p') (q + q')) z := by
  refine (hf.add hg).congr_fderiv ?_
  exact eq_of_complex_lem_426 p q p' q'

theorem complex_deriv_lem_116 (c z : ℂ) : HasFDerivAt (fun _ : ℂ => c) (complexDef_606 0 0) z := by
  refine (hasFDerivAt_const c z).congr_fderiv ?_
  ext1 k; simp [complex_eq_lem_245]

theorem complex_deriv_lem_157 {F : ℂ → ℝ} {p q r t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (complexDef_606 p q) t)
    (hr : p = r) : HasFDerivAt (fun s => (F s : ℂ)) (complexDef_606 r ((starRingEnd ℂ) r)) t := by
  rw [← hr, ← complex_eq_of_deriv_lem_3 h]; exact h

theorem aux_sym_6697 {N : ℕ} (v : AuxStruct22 N) : 0 ≤ aux_sym_5167.AuxNs5459.aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_le_lem_248 {N : ℕ} (u w : AuxStruct22 N) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ aux_sym_5167.AuxNs5459.aux_sym_1914 u * aux_sym_5167.AuxNs5459.aux_sym_1914 w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)
  have e1 : (inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)) = star u ⬝ᵥ w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ v : AuxStruct22 N, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 = aux_sym_5167.AuxNs5459.aux_sym_1914 v := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e1] at h
  calc ‖star u ⬝ᵥ w‖ ^ 2 ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin N))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, e2, e2]

open aux_sym_5167.AuxNs5459 in
theorem complex_deriv_of_analytic_lem {N : ℕ} (X V : ℂ → AuxStruct22 N) (a : ℂ → ℂ) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (h_step_54353 : X z ≠ 0) :
    (aux_sym_1914 (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / aux_sym_1914 (X z)) • deriv X z) -
      aux_decl_566 (X z) (V z) * aux_sym_1914 (deriv X z)) / aux_sym_1914 (X z) =
    ‖aux_sym_310 (fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t)) z 1 - deriv a z‖ ^ 2 +
      aux_sym_3547 (fun t => aux_decl_566 (X t) (V t)) z 1 +
      ‖aux_sym_1609 (fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t)) z 1‖ ^ 2 +
      2 * (aux_sym_310 (fun t => (aux_decl_566 (X t) (V t) : ℂ)) z 1 * aux_sym_1609 (fun t => (Real.log (aux_sym_1914 (X t)) : ℂ)) z 1).re := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (aux_sym_1914 (X t) : ℂ)) = fun t => aux_sym_71 X V t * (aux_sym_71 X X t)⁻¹ := by
    funext t; rw [aux_eq_lem_7042, div_eq_mul_inv]; rfl
  have h_step_22640 := ne_zero_of_complex_lem_72 h_step_54353
  have hρ := deriv_of_complex_analytic_lem_3 hX hX
  have hi := deriv_of_complex_lem hρ h_step_22640
  have h_step_28935 := deriv_of_complex_lem_24 (deriv_of_complex_analytic_lem_3 hX hV) hi
  rw [hP, aux_eq_lem_15258 h_step_28935, eq_of_complex_lem_239 h_step_28935]
  have hL : (fun t => ((Real.log (aux_sym_1914 (X t)) : ℝ) : ℂ)) = fun t => Complex.log (aux_sym_71 X X t) := by
    funext t; rw [Complex.ofReal_log (aux_sym_6697 _), aux_eq_lem_7042]; rfl
  have h_step_16580 : aux_sym_71 X X z ∈ Complex.slitPlane := by
    rw [aux_sym_71, ← aux_eq_lem_7042]; exact Complex.ofReal_mem_slitPlane.2 (aux_lt_lem_788 h_step_54353)
  have h_step_30822 := deriv_of_complex_lem_28 (Complex.hasDerivAt_log h_step_16580) hρ
  rw [hL, eq_of_complex_lem_239 h_step_30822]
  set aux_sym_6514 : ℂ → ℂ := fun t => ((aux_sym_71 X (deriv X) t * aux_sym_71 V V t + aux_sym_71 X X t * aux_sym_71 V (deriv V) t -
      aux_sym_71 X (deriv V) t * aux_sym_71 V X t - aux_sym_71 X V t * aux_sym_71 V (deriv X) t) * aux_sym_71 X X t -
      2 * (aux_sym_71 X X t * aux_sym_71 V V t - aux_sym_71 X V t * aux_sym_71 V X t) * aux_sym_71 X (deriv X) t) *
      ((aux_sym_71 X X t)⁻¹ * (aux_sym_71 X X t)⁻¹ * (aux_sym_71 X X t)⁻¹) with h_step_38071
  have h_step_46593 : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (aux_decl_566 (X s) (V s) : ℂ))
      (complexDef_606 (aux_sym_6514 t) ((starRingEnd ℂ) (aux_sym_6514 t))) t := by
    filter_upwards [hX.eventually_analyticAt, hV.eventually_analyticAt,
      hX.continuousAt.eventually_ne h_step_54353] with t h_step_10031 h_step_28709 h_step_46870
    have h_step_2440 := ne_zero_of_complex_lem_72 h_step_46870
    have h_step_34418 := deriv_of_complex_analytic_lem_3 h_step_10031 h_step_10031
    have aux_sym_6565 := deriv_of_complex_lem h_step_34418 h_step_2440
    have h := deriv_of_complex_lem_24 (deriv_of_complex_lem_12 (deriv_of_complex_lem_24 h_step_34418 (deriv_of_complex_analytic_lem_3 h_step_28709 h_step_28709))
      (deriv_of_complex_lem_24 (deriv_of_complex_analytic_lem_3 h_step_10031 h_step_28709) (deriv_of_complex_analytic_lem_3 h_step_28709 h_step_10031))) (deriv_of_complex_lem_24 aux_sym_6565 aux_sym_6565)
    have h_step_55675 : (fun s => (aux_decl_566 (X s) (V s) : ℂ)) = fun s => (aux_sym_71 X X s * aux_sym_71 V V s -
        aux_sym_71 X V s * aux_sym_71 V X s) * ((aux_sym_71 X X s)⁻¹ * (aux_sym_71 X X s)⁻¹) := by
      funext s; rw [complex_lem_21, div_eq_mul_inv, pow_two, mul_inv]; rfl
    rw [← h_step_55675] at h
    refine complex_deriv_lem_157 h ?_
    simp only [h_step_38071]
    field_simp
    ring
  have h_step_51737 : HasFDerivAt aux_sym_6514 _ z :=
    deriv_of_complex_lem_24 (deriv_of_complex_lem_12 (deriv_of_complex_lem_24 (deriv_of_complex_lem_12 (deriv_of_complex_lem_12 (deriv_of_complex_lem_37
      (deriv_of_complex_lem_24 (deriv_of_complex_analytic_lem_3 hX hX.deriv) (deriv_of_complex_analytic_lem_3 hV hV))
      (deriv_of_complex_lem_24 hρ (deriv_of_complex_analytic_lem_3 hV hV.deriv)))
      (deriv_of_complex_lem_24 (deriv_of_complex_analytic_lem_3 hX hV.deriv) (deriv_of_complex_analytic_lem_3 hV hX)))
      (deriv_of_complex_lem_24 (deriv_of_complex_analytic_lem_3 hX hV) (deriv_of_complex_analytic_lem_3 hV hX.deriv))) hρ)
      (deriv_of_complex_lem_24 (deriv_of_complex_lem_24 (complex_deriv_lem_116 2 z) (deriv_of_complex_lem_12
        (deriv_of_complex_lem_24 hρ (deriv_of_complex_analytic_lem_3 hV hV))
        (deriv_of_complex_lem_24 (deriv_of_complex_analytic_lem_3 hX hV) (deriv_of_complex_analytic_lem_3 hV hX))))
        (deriv_of_complex_analytic_lem_3 hX hX.deriv)))
      (deriv_of_complex_lem_24 (deriv_of_complex_lem_24 hi hi) hi)
  rw [eq_of_complex_deriv_lem_28 h_step_46593 h_step_51737, aux_eq_lem_15258 h_step_46593.self_of_nhds]
  have h_step_16372 : ∀ (L : ℝ) (E : ℂ), (L : ℂ) = E → L = E.re := fun L E h => by rw [← h, Complex.ofReal_re]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re := fun w => by rw [Complex.mul_conj']; norm_cast
  have h2 : ∀ w : ℂ, 2 * w.re = (w + (starRingEnd ℂ) w).re := fun w => by rw [Complex.add_conj]; simp
  have h4 : ∀ a b c d : ℂ, a.re + b.re + c.re + d.re = (a + b + c + d).re := fun a b c d => by simp
  rw [hn, hn, h2, h4]
  apply h_step_16372
  push_cast [aux_eq_lem_7042, complex_lem_21]
  simp only [h_step_38071, aux_sym_71, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, map_sub, map_add, map_mul, map_neg, map_inv₀, map_div₀, map_pow, map_ofNat, complex_eq_lem_140,
    Complex.star_def, zero_mul, zero_add]
  have h0 : star (X z) ⬝ᵥ X z ≠ 0 := h_step_22640
  field_simp
  ring

open aux_sym_5167.AuxNs5459 in
theorem deriv_norm_le_of_complex_lem_3 {N : ℕ} (X V : ℂ → AuxStruct22 N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (h_step_54353 : X z ≠ 0) :
    ‖aux_sym_1609 (fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t)) z 1‖ ^ 2 ≤ aux_decl_566 (X z) (deriv X z) * aux_decl_566 (X z) (V z) := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (aux_sym_1914 (X t) : ℂ)) = fun t => aux_sym_71 X V t * (aux_sym_71 X X t)⁻¹ := by
    funext t; rw [aux_eq_lem_7042, div_eq_mul_inv]; rfl
  have h_step_22640 := ne_zero_of_complex_lem_72 h_step_54353
  have h_step_28935 := deriv_of_complex_lem_24 (deriv_of_complex_analytic_lem_3 hX hV) (deriv_of_complex_lem (deriv_of_complex_analytic_lem_3 hX hX) h_step_22640)
  rw [hP, eq_of_complex_lem_239 h_step_28935]
  have hr : 0 < aux_sym_1914 (X z) := aux_lt_lem_788 h_step_54353
  have hρ : star (X z) ⬝ᵥ X z ≠ 0 := h_step_22640
  set u := deriv X z - (star (X z) ⬝ᵥ deriv X z / star (X z) ⬝ᵥ X z) • X z with hu
  set w := V z - (star (X z) ⬝ᵥ V z / star (X z) ⬝ᵥ X z) • X z with hw
  set q := aux_sym_71 (deriv X) V z * (aux_sym_71 X X z)⁻¹ +
    aux_sym_71 X V z * (-(aux_sym_71 X X z ^ 2)⁻¹ * aux_sym_71 (deriv X) X z) with hq
  have c1 : q * (aux_sym_1914 (X z) : ℂ) = star u ⬝ᵥ w := by
    simp only [hq, hu, hw, aux_sym_71, aux_eq_lem_7042, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, complex_eq_lem_140, Complex.star_def]
    field_simp
    ring
  have c2 : ((aux_decl_566 (X z) (deriv X z) * aux_sym_1914 (X z) : ℝ) : ℂ) = ((aux_sym_1914 u : ℝ) : ℂ) := by
    push_cast [aux_eq_lem_7042, complex_lem_21]
    simp only [hu, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, complex_eq_lem_140, Complex.star_def]
    field_simp
    ring
  have aux_sym_10146 : ((aux_decl_566 (X z) (V z) * aux_sym_1914 (X z) : ℝ) : ℂ) = ((aux_sym_1914 w : ℝ) : ℂ) := by
    push_cast [aux_eq_lem_7042, complex_lem_21]
    simp only [hw, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, complex_eq_lem_140, Complex.star_def]
    field_simp
    ring
  have aux_sym_5336 : ‖q‖ * aux_sym_1914 (X z) = ‖star u ⬝ᵥ w‖ := by
    rw [← c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have aux_sym_5555 : aux_decl_566 (X z) (deriv X z) * aux_sym_1914 (X z) = aux_sym_1914 u := by exact_mod_cast c2
  have aux_sym_3657 : aux_decl_566 (X z) (V z) * aux_sym_1914 (X z) = aux_sym_1914 w := by exact_mod_cast aux_sym_10146
  have cs := norm_le_lem_248 u w
  rw [← aux_sym_5336, ← aux_sym_5555, ← aux_sym_3657] at cs
  have h5 : ‖q‖ ^ 2 * aux_sym_1914 (X z) ^ 2 ≤ (aux_decl_566 (X z) (deriv X z) * aux_decl_566 (X z) (V z)) * aux_sym_1914 (X z) ^ 2 := by
    nlinarith [cs]
  exact le_of_mul_le_mul_right h5 (by positivity)

end aux_sym_5167.AuxNs5459.AuxNs2367.MeasureMatrixNs30
