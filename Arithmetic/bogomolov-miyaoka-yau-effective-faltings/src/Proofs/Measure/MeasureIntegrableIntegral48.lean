import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs3279

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff ComplexConjugate
open AuxNs5459 (AuxStruct22 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015 auxDef_8083)

variable {n : ℕ}

theorem aux_decl_363 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : AuxStruct22 n → F} {y : AuxStruct22 n}
    (h : ContDiffAt ℝ 2 f y) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) ∧ DifferentiableAt ℝ (fderiv ℝ f) y := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  · exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem eq_of_nhds_lem_4 {f g : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 n) :
    aux_sym_3547 f y v = aux_sym_3547 g y v := by
  unfold AuxNs5459.aux_sym_3547
  rw [h.fderiv.fderiv_eq]

theorem aux_eq_lem_15540 {f g : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : AuxStruct22 n) :
    aux_sym_3547 (fun z => f z + g z) y v = aux_sym_3547 f y v + aux_sym_3547 g y v := by
  obtain ⟨hf1, hf2⟩ := aux_decl_363 hf
  obtain ⟨hg1, hg2⟩ := aux_decl_363 hg
  have e : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.add b.hasFDerivAt).fderiv
  unfold AuxNs5459.aux_sym_3547
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z + fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

theorem aux_eq_lem_13675 {f g : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : AuxStruct22 n) :
    aux_sym_3547 (fun z => f z - g z) y v = aux_sym_3547 f y v - aux_sym_3547 g y v := by
  obtain ⟨hf1, hf2⟩ := aux_decl_363 hf
  obtain ⟨hg1, hg2⟩ := aux_decl_363 hg
  have e : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv
  unfold AuxNs5459.aux_sym_3547
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.sub hg2.hasFDerivAt).fderiv]
  simp only [sub_apply]
  ring

theorem aux_eq_lem_9314 {f : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hf : ContDiffAt ℝ 2 f y) (c : ℝ)
    (v : AuxStruct22 n) : aux_sym_3547 (fun z => c * f z) y v = c * aux_sym_3547 f y v := by
  obtain ⟨hf1, hf2⟩ := aux_decl_363 hf
  have e : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [hf1] with z a
    exact (a.hasFDerivAt.const_mul c).fderiv
  unfold AuxNs5459.aux_sym_3547
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => c • fderiv ℝ f z) _ y from
    hf2.hasFDerivAt.const_smul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem aux_eq_zero_lem_1673 (c : ℝ) (y v : AuxStruct22 n) : aux_sym_3547 (fun _ => c) y v = 0 := by
  unfold AuxNs5459.aux_sym_3547
  simp

theorem deriv_eq_lem_13 {f g : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : AuxStruct22 n) :
    aux_sym_3547 (fun z => f z * g z) y v = f y * aux_sym_3547 g y v + aux_sym_3547 f y v * g y +
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  obtain ⟨hf1, hf2⟩ := aux_decl_363 hf
  obtain ⟨hg1, hg2⟩ := aux_decl_363 hg
  have e : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.mul b.hasFDerivAt).fderiv
  have d : HasFDerivAt (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) _ y :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.smul hg2.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul hf2.hasFDerivAt)
  unfold AuxNs5459.aux_sym_3547
  rw [e.fderiv_eq, d.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem complex_deriv_eq_lem_60 (f : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) :
    complexDef_197 f y v = ((fderiv ℝ f y v : ℂ) - I * (fderiv ℝ f y (I • v) : ℂ)) / 2 := by
  have key : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
    by_cases h : DifferentiableAt ℝ f y
    · exact (ofRealCLM.hasFDerivAt.comp y h.hasFDerivAt).fderiv
    · have h' : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := fun h' => h (by
        have := reCLM.differentiableAt.comp y h'
        convert this using 1
        funext z
        simp)
      rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
      simp
  simp only [complexDef_197, AuxNs5459.aux_sym_310, key, ContinuousLinearMap.comp_apply, ofRealCLM_apply]

theorem deriv_lem_20 (f g : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) :
    2 * (complexDef_197 f y v * conj (complexDef_197 g y v)).re =
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  rw [complex_deriv_eq_lem_60, complex_deriv_eq_lem_60]
  simp [Complex.mul_re, Complex.mul_im, map_ofNat]
  ring

theorem deriv_norm_le_lem_4 (f : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) :
    |aux_sym_3547 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  unfold AuxNs5459.aux_sym_3547
  set A := fderiv ℝ (fderiv ℝ f) y
  have hI : ‖(I • v : AuxStruct22 n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 : |A v v| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A v v| = ‖A v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := A.le_opNorm₂ v v
      _ = _ := by ring
  have h2 : |A (I • v) (I • v)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A (I • v) (I • v)| = ‖A (I • v) (I • v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖I • v‖ * ‖I • v‖ := A.le_opNorm₂ _ _
      _ = _ := by rw [hI]; ring
  have hp : 0 ≤ ‖A‖ * ‖v‖ ^ 2 := by positivity
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem deriv_of_complex_lem_22 {g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hg : DifferentiableAt ℝ (fderiv ℝ g) y)
    (u w : AuxStruct22 n) : fderiv ℝ (fun z => aux_sym_1609 g z u) y w =
      (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
  have h1 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have h2 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) y)
  have h : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u))) _ y :=
    (h1.add (h2.const_mul I)).const_mul _
  have e : (fun z => aux_sym_1609 g z u) =
      fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) := by
    funext z
    simp only [AuxNs5459.aux_sym_1609]
    ring
  rw [e, h.fderiv]
  simp
  ring

theorem eq_of_complex_lem_400 {g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hg : ContDiffAt ℝ 2 g y) (u v : AuxStruct22 n) :
    aux_sym_1609 (fun z => aux_sym_1609 g z u) y v = aux_sym_1609 (fun z => aux_sym_1609 g z v) y u := by
  have hs := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd := (aux_decl_363 hg).2
  show (fderiv ℝ (fun z => aux_sym_1609 g z u) y v + I * fderiv ℝ (fun z => aux_sym_1609 g z u) y (I • v)) / 2 =
    (fderiv ℝ (fun z => aux_sym_1609 g z v) y u + I * fderiv ℝ (fun z => aux_sym_1609 g z v) y (I • u)) / 2
  rw [deriv_of_complex_lem_22 hd, deriv_of_complex_lem_22 hd, deriv_of_complex_lem_22 hd, deriv_of_complex_lem_22 hd]
  rw [hs.eq u v, hs.eq u (I • v), hs.eq (I • u) v, hs.eq (I • u) (I • v)]
  ring

theorem eq_of_deriv_lem_6 {f g : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : AuxStruct22 n) :
    complexDef_197 (fun z => f z + g z) y v = complexDef_197 f y v + complexDef_197 g y v := by
  rw [complex_deriv_eq_lem_60, complex_deriv_eq_lem_60, complex_deriv_eq_lem_60, (show HasFDerivAt (fun z => f z + g z) _ y from
    hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp
  ring

theorem eq_of_nhds_lem_8 {f g : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (v : AuxStruct22 n) :
    complexDef_197 f y v = complexDef_197 g y v := by
  rw [complex_deriv_eq_lem_60, complex_deriv_eq_lem_60, h.fderiv_eq]

theorem aux_eq_lem_9397 {τ₁ τ₂ : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (h1 : ContDiffAt ℝ 2 τ₁ y)
    (h2 : ContDiffAt ℝ 2 τ₂ y) (φ : AuxStruct22 n → ℝ) (a : AuxStruct22 n) (b : ℂ) :
    aux_sym_3781 (τ₁ + τ₂) φ y a b = aux_sym_3781 τ₁ φ y a b + aux_sym_3781 τ₂ φ y a b := by
  have hl := aux_eq_lem_15540 h1 h2 a
  have hr := eq_of_deriv_lem_6 (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) a
  simp only [aux_sym_3781, Pi.add_apply]
  rw [show (τ₁ + τ₂ : AuxStruct22 n → ℝ) = fun z => τ₁ z + τ₂ z from rfl, hl, hr]
  simp only [map_add, mul_add, Complex.add_re]
  ring

theorem aux_lem_13889 (φ : AuxStruct22 n → ℝ) (y a : AuxStruct22 n) (b : ℂ) : aux_sym_3781 0 φ y a b = 0 := by
  have hl : aux_sym_3547 (0 : AuxStruct22 n → ℝ) y a = 0 := aux_eq_zero_lem_1673 0 y a
  simp [aux_sym_3781, hl, complex_deriv_eq_lem_60]

theorem sum_eq_of_complex_lem_41 (k : ℕ) (t : Fin k → AuxStruct22 n → ℝ) (φ : AuxStruct22 n → ℝ) (y a : AuxStruct22 n)
    (b : ℂ) (h : ∀ i, ContDiffAt ℝ 2 (t i) y) :
    aux_sym_3781 (∑ i, t i) φ y a b = ∑ i, aux_sym_3781 (t i) φ y a b := by
  induction k with
  | zero => simp [aux_lem_13889]
  | succ k ih =>
    have hs : ContDiffAt ℝ 2 (∑ i : Fin k, t i.succ) y := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum fun i _ => h i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, aux_eq_lem_9397 (h 0) hs,
      ih (fun i => t i.succ) fun i => h i.succ]

theorem eq_of_complex_nhds_lem_9 {τ τ' φ φ' : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (hτ : τ =ᶠ[𝓝 y] τ')
    (hφ : φ =ᶠ[𝓝 y] φ') (a : AuxStruct22 n) (b : ℂ) : aux_sym_3781 τ φ y a b = aux_sym_3781 τ' φ' y a b := by
  simp only [aux_sym_3781]
  rw [hτ.eq_of_nhds, hφ.eq_of_nhds, eq_of_nhds_lem_4 hτ, eq_of_nhds_lem_4 hφ, eq_of_nhds_lem_8 hτ]

theorem deriv_eq_zero_of_complex_nhds_lem {f : AuxStruct22 n → ℂ} {z : AuxStruct22 n} (h : f =ᶠ[𝓝 z] 0) : fderiv ℝ f z = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply (0 : ℂ)

theorem continuous_of_complex_lem_3 {F : AuxStruct22 n → ℂ} {K O : Set (AuxStruct22 n)} (hK : IsClosed K) (h_step_25852 : K ⊆ O)
    (hF : ∀ z ∈ O, ContinuousAt F z) (h0 : ∀ z ∉ K, F z = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact hF z hz
  · have h_step_43403 : z ∉ K := fun h => hz (h_step_25852 h)
    have e : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z] F := by
      filter_upwards [hK.isOpen_compl.mem_nhds h_step_43403] with w hw
      exact (h0 w hw).symm
    exact continuousAt_const.congr e

theorem deriv_of_complex_lem_25 {O : Set (AuxStruct22 n)} {θ : AuxStruct22 n → ℂ} (hθ : auxDef_8083 O θ) (c : ℂ) (v : AuxStruct22 n) :
    auxDef_8083 O (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hD := (contDiff_infty_iff_fderiv.mp h1).2
  have hsub : Function.support (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) ⊆
      Function.support (fderiv ℝ θ) := by
    intro z hz h
    rw [Function.mem_support] at hz
    apply hz
    simp [h]
  refine ⟨?_, (h2.fderiv ℝ).mono hsub, (closure_mono hsub).trans
    ((tsupport_fderiv_subset ℝ).trans h3)⟩
  exact ((hD.clm_apply contDiff_const).add
    (contDiff_const.mul (hD.clm_apply contDiff_const))).div_const 2

theorem integrable_deriv_of_complex_lem {h : AuxStruct22 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : AuxStruct22 n) : Integrable (fun z => fderiv ℝ h z w) :=
  ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ w)

theorem integral_deriv_eq_zero_of_complex_lem_2 {h : AuxStruct22 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : AuxStruct22 n) : ∫ z, fderiv ℝ h z w = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := h) (v := w) (by simp) (by simpa using integrable_deriv_of_complex_lem hc hs w)
    (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable (by simp) x)
  simpa using this

theorem integral_deriv_eq_zero_of_complex_lem_3 {h : AuxStruct22 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (c : ℂ)
    (v : AuxStruct22 n) : ∫ z, (fderiv ℝ h z v + c * fderiv ℝ h z (I • v)) / 2 = 0 := by
  rw [integral_div, integral_add (integrable_deriv_of_complex_lem hc hs v) ((integrable_deriv_of_complex_lem hc hs _).const_mul c),
    integral_const_mul, integral_deriv_eq_zero_of_complex_lem_2 hc hs, integral_deriv_eq_zero_of_complex_lem_2 hc hs]
  simp

theorem integral_eq_of_complex_deriv_lem {O : Set (AuxStruct22 n)} {g θ : AuxStruct22 n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : auxDef_8083 O θ) (D : (AuxStruct22 n → ℂ) → AuxStruct22 n → ℂ)
    (h0 : ∀ f z, fderiv ℝ f z = 0 → D f z = 0) (hint : ∫ z, D (fun z => g z * θ z) z = 0)
    (aux_sym_8200 : ∀ z ∈ O, D (fun z => g z * θ z) z = g z * D θ z + D g z * θ z)
    (hcg : ∀ z ∈ O, ContinuousAt (D g) z) (h_step_39646 : Continuous (D θ)) :
    ∫ y in O, g y * D θ y = -∫ y in O, D g y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have ev : ∀ z ∉ tsupport θ, θ =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.mp hz
  have hA : ∀ z ∉ tsupport θ, g z * D θ z = 0 := fun z hz => by
    rw [h0 θ z (deriv_eq_zero_of_complex_nhds_lem (ev z hz)), mul_zero]
  have hB : ∀ z ∉ tsupport θ, D g z * θ z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hP : ∀ z ∉ tsupport θ, D (fun z => g z * θ z) z = 0 := fun z hz => by
    refine h0 _ z (deriv_eq_zero_of_complex_nhds_lem ?_)
    filter_upwards [ev z hz] with w hw
    simp [hw]
  have iA : Integrable (fun z => g z * D θ z) :=
    (continuous_of_complex_lem_3 (isClosed_tsupport θ) h3 (fun z hz =>
      (hg.continuousOn.continuousAt (hO.mem_nhds hz)).mul h_step_39646.continuousAt) hA
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hA)
  have aux_sym_6562 : Integrable (fun z => D g z * θ z) :=
    (continuous_of_complex_lem_3 (isClosed_tsupport θ) h3 (fun z hz =>
      (hcg z hz).mul h1.continuous.continuousAt) hB
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hB)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hA z (fun h => hz (h3 h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hB z (fun h => hz (h3 h)))]
  have sum : (∫ z, g z * D θ z) + ∫ z, D g z * θ z = 0 := by
    rw [← integral_add iA aux_sym_6562, ← hint]
    congr 1
    funext z
    by_cases hz : z ∈ O
    · rw [aux_sym_8200 z hz]
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      rw [hA z hz', hB z hz', hP z hz', add_zero]
  exact eq_neg_of_add_eq_zero_left sum

theorem aux_decl_453 (aux_sym_5369 : ComplexDerivNormStruct) {O : Set (AuxStruct22 n)} {g θ : AuxStruct22 n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : auxDef_8083 O θ) (v : AuxStruct22 n) :
    auxDef_8083 O (fun z => g z * θ z) ∧ auxDef_8083 O (fun z => conj (θ z)) ∧
    auxDef_8083 O (fun z => aux_sym_310 θ z v) ∧ auxDef_8083 O (fun z => aux_sym_1609 θ z v) ∧
    ∫ y in O, g y * aux_sym_310 θ y v = -∫ y in O, aux_sym_310 g y v * θ y ∧
    ∫ y in O, g y * aux_sym_1609 θ y v = -∫ y in O, aux_sym_1609 g y v * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have aux_sym_1682 : ∀ f : AuxStruct22 n → ℂ, (fun z => aux_sym_310 f z v) =
      fun z => (fderiv ℝ f z v + (-I) * fderiv ℝ f z (I • v)) / 2 := fun f => by
    funext z
    simp only [AuxNs5459.aux_sym_310]
    ring
  have eB : ∀ f : AuxStruct22 n → ℂ, (fun z => aux_sym_1609 f z v) =
      fun z => (fderiv ℝ f z v + I * fderiv ℝ f z (I • v)) / 2 := fun f => rfl
  have aux_sym_8498 : auxDef_8083 O (fun z => aux_sym_310 θ z v) := by
    rw [aux_sym_1682]
    exact deriv_of_complex_lem_25 ⟨h1, h2, h3⟩ (-I) v
  have aux_sym_1948 : auxDef_8083 O (fun z => aux_sym_1609 θ z v) := by
    rw [eB]
    exact deriv_of_complex_lem_25 ⟨h1, h2, h3⟩ I v
  have aux_sym_8983 : auxDef_8083 O (fun z => g z * θ z) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h2.mul_left, tsupport_mul_subset_right.trans h3⟩
    by_cases hz : z ∈ O
    · exact (hg.contDiffAt (hO.mem_nhds hz)).mul h1.contDiffAt
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  have aux_sym_2812 : auxDef_8083 O (fun z => conj (θ z)) :=
    ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero _) θ).trans h3⟩
  have hP1 : ContDiff ℝ 1 (fun z => g z * θ z) := aux_sym_8983.1.of_le (by simp)
  have dg : ∀ z ∈ O, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have h_step_53478 : ∀ z, DifferentiableAt ℝ θ z := fun z => h1.differentiable (by simp) z
  refine ⟨aux_sym_8983, aux_sym_2812, aux_sym_8498, aux_sym_1948, ?_, ?_⟩
  · refine integral_eq_of_complex_deriv_lem hO hg ⟨h1, h2, h3⟩ (fun f z => aux_sym_310 f z v)
      (fun f z h => by simp [AuxNs5459.aux_sym_310, h]) ?_
      (fun z hz => (aux_sym_5369.ring n g θ z v (dg z hz) (h_step_53478 z)).2.2.2.2.1)
      (fun z hz => (aux_sym_5369.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).1.continuousAt)
      aux_sym_8498.1.continuous
    have := integral_deriv_eq_zero_of_complex_lem_3 hP1 aux_sym_8983.2.1 (-I) v
    rw [← this, ← aux_sym_1682]
  · refine integral_eq_of_complex_deriv_lem hO hg ⟨h1, h2, h3⟩ (fun f z => aux_sym_1609 f z v)
      (fun f z h => by simp [AuxNs5459.aux_sym_1609, h]) ?_
      (fun z hz => (aux_sym_5369.ring n g θ z v (dg z hz) (h_step_53478 z)).2.2.2.2.2)
      (fun z hz => (aux_sym_5369.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).2.continuousAt)
      aux_sym_1948.1.continuous
    exact integral_deriv_eq_zero_of_complex_lem_3 hP1 aux_sym_8983.2.1 I v

end AuxNs3279

theorem AuxNs3279 : auxDef_9125 := by
  intro aux_sym_5369
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g c y v hf hg
    refine ⟨AuxNs3279.aux_eq_lem_15540 hf hg v, AuxNs3279.aux_eq_lem_13675 hf hg v,
      AuxNs3279.aux_eq_lem_9314 hf c v, AuxNs3279.aux_eq_zero_lem_1673 c y v, ?_⟩
    rw [AuxNs3279.deriv_eq_lem_13 hf hg v, AuxNs3279.deriv_lem_20]
  · intro n f g y v
    exact ⟨AuxNs3279.deriv_norm_le_lem_4 f y v, fun h => AuxNs3279.eq_of_nhds_lem_4 h v⟩
  · intro n g y u v hg
    exact AuxNs3279.eq_of_complex_lem_400 hg u v
  · intro n O g θ v hO hg hθ
    exact AuxNs3279.aux_decl_453 aux_sym_5369 hO hg hθ v
  · intro n k t φ y a b h
    exact AuxNs3279.sum_eq_of_complex_lem_41 k t φ y a b h
  · intro n τ τ' φ φ' y a b
    refine ⟨fun h1 h2 => AuxNs3279.eq_of_complex_nhds_lem_9 h1 h2 a b, fun hy => ?_⟩
    rw [AuxNs3279.eq_of_complex_nhds_lem_9 (notMem_tsupport_iff_eventuallyEq.mp hy)
      (Filter.EventuallyEq.refl _ φ) a b, AuxNs3279.aux_lem_13889]

end aux_sym_5167.aux_sym_7962.AuxNs289
