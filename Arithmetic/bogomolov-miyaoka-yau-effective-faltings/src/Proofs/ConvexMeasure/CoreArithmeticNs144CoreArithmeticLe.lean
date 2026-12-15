import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs1014

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space2 derivDef_60 derivDef_8 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4)

variable {n : ℕ}

theorem IsCoreArithmeticLePred4 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space2 n → F} {y : Space2 n}
    (h : ContDiffAt ℝ 2 f y) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) ∧ DifferentiableAt ℝ (fderiv ℝ f) y := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  · exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem complex_analytic_eq_lem_344 {f g : Space2 n → ℝ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (v : Space2 n) :
    derivDef_60 f y v = derivDef_60 g y v := by
  unfold Hyperbolic.derivDef_60
  rw [h.fderiv.fderiv_eq]

theorem matrix_linear_eq_lem_13148 {f g : Space2 n → ℝ} {y : Space2 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space2 n) :
    derivDef_60 (fun z => f z + g z) y v = derivDef_60 f y v + derivDef_60 g y v := by
  obtain ⟨hf1, hf2⟩ := IsCoreArithmeticLePred4 hf
  obtain ⟨hg1, hg2⟩ := IsCoreArithmeticLePred4 hg
  have e : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.add b.hasFDerivAt).fderiv
  unfold Hyperbolic.derivDef_60
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z + fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

theorem core_arithmetic_eq_lem_21254 {f g : Space2 n → ℝ} {y : Space2 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space2 n) :
    derivDef_60 (fun z => f z - g z) y v = derivDef_60 f y v - derivDef_60 g y v := by
  obtain ⟨hf1, hf2⟩ := IsCoreArithmeticLePred4 hf
  obtain ⟨hg1, hg2⟩ := IsCoreArithmeticLePred4 hg
  have e : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv
  unfold Hyperbolic.derivDef_60
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.sub hg2.hasFDerivAt).fderiv]
  simp only [sub_apply]
  ring

theorem core_arithmetic_eq_lem_14452 {f : Space2 n → ℝ} {y : Space2 n} (hf : ContDiffAt ℝ 2 f y) (c : ℝ)
    (v : Space2 n) : derivDef_60 (fun z => c * f z) y v = c * derivDef_60 f y v := by
  obtain ⟨hf1, hf2⟩ := IsCoreArithmeticLePred4 hf
  have e : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [hf1] with z a
    exact (a.hasFDerivAt.const_mul c).fderiv
  unfold Hyperbolic.derivDef_60
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => c • fderiv ℝ f z) _ y from
    hf2.hasFDerivAt.const_smul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem deriv_eq_zero_lem_116 (c : ℝ) (y v : Space2 n) : derivDef_60 (fun _ => c) y v = 0 := by
  unfold Hyperbolic.derivDef_60
  simp

theorem deriv_eq_lem_528 {f g : Space2 n → ℝ} {y : Space2 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : Space2 n) :
    derivDef_60 (fun z => f z * g z) y v = f y * derivDef_60 g y v + derivDef_60 f y v * g y +
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  obtain ⟨hf1, hf2⟩ := IsCoreArithmeticLePred4 hf
  obtain ⟨hg1, hg2⟩ := IsCoreArithmeticLePred4 hg
  have e : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.mul b.hasFDerivAt).fderiv
  have d : HasFDerivAt (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) _ y :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.smul hg2.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul hf2.hasFDerivAt)
  unfold Hyperbolic.derivDef_60
  rw [e.fderiv_eq, d.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem deriv_eq_lem_756 (f : Space2 n → ℝ) (y v : Space2 n) :
    diffDerivDef f y v = ((fderiv ℝ f y v : ℂ) - I * (fderiv ℝ f y (I • v) : ℂ)) / 2 := by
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
  simp only [diffDerivDef, Hyperbolic.derivDef_8, key, ContinuousLinearMap.comp_apply, ofRealCLM_apply]

theorem deriv_eq_lem_494 (f g : Space2 n → ℝ) (y v : Space2 n) :
    2 * (diffDerivDef f y v * conj (diffDerivDef g y v)).re =
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  rw [deriv_eq_lem_756, deriv_eq_lem_756]
  simp [Complex.mul_re, Complex.mul_im, map_ofNat]
  ring

theorem deriv_norm_abs_le_lem_2 (f : Space2 n → ℝ) (y v : Space2 n) :
    |derivDef_60 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  unfold Hyperbolic.derivDef_60
  set A := fderiv ℝ (fderiv ℝ f) y
  have hI : ‖(I • v : Space2 n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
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

theorem deriv_eq_of_diff_lem_46 {g : Space2 n → ℂ} {y : Space2 n} (hg : DifferentiableAt ℝ (fderiv ℝ g) y)
    (u w : Space2 n) : fderiv ℝ (fun z => derivDef_32 g z u) y w =
      (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
  have h1 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have h2 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) y)
  have h : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u))) _ y :=
    (h1.add (h2.const_mul I)).const_mul _
  have e : (fun z => derivDef_32 g z u) =
      fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) := by
    funext z
    simp only [Hyperbolic.derivDef_32]
    ring
  rw [e, h.fderiv]
  simp
  ring

theorem convex_measure_eq_lem_2818 {g : Space2 n → ℂ} {y : Space2 n} (hg : ContDiffAt ℝ 2 g y) (u v : Space2 n) :
    derivDef_32 (fun z => derivDef_32 g z u) y v = derivDef_32 (fun z => derivDef_32 g z v) y u := by
  have hs := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd := (IsCoreArithmeticLePred4 hg).2
  show (fderiv ℝ (fun z => derivDef_32 g z u) y v + I * fderiv ℝ (fun z => derivDef_32 g z u) y (I • v)) / 2 =
    (fderiv ℝ (fun z => derivDef_32 g z v) y u + I * fderiv ℝ (fun z => derivDef_32 g z v) y (I • u)) / 2
  rw [deriv_eq_of_diff_lem_46 hd, deriv_eq_of_diff_lem_46 hd, deriv_eq_of_diff_lem_46 hd, deriv_eq_of_diff_lem_46 hd]
  rw [hs.eq u v, hs.eq u (I • v), hs.eq (I • u) v, hs.eq (I • u) (I • v)]
  ring

theorem convex_measure_eq_of_diff_lem_42 {f g : Space2 n → ℝ} {y : Space2 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : Space2 n) :
    diffDerivDef (fun z => f z + g z) y v = diffDerivDef f y v + diffDerivDef g y v := by
  rw [deriv_eq_lem_756, deriv_eq_lem_756, deriv_eq_lem_756, (show HasFDerivAt (fun z => f z + g z) _ y from
    hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp
  ring

theorem convex_measure_eq_lem_6278 {f g : Space2 n → ℝ} {y : Space2 n} (h : f =ᶠ[𝓝 y] g) (v : Space2 n) :
    diffDerivDef f y v = diffDerivDef g y v := by
  rw [deriv_eq_lem_756, deriv_eq_lem_756, h.fderiv_eq]

theorem sum_mem_lem_1176 {τ₁ τ₂ : Space2 n → ℝ} {y : Space2 n} (h1 : ContDiffAt ℝ 2 τ₁ y)
    (h2 : ContDiffAt ℝ 2 τ₂ y) (φ : Space2 n → ℝ) (a : Space2 n) (b : ℂ) :
    defect (τ₁ + τ₂) φ y a b = defect τ₁ φ y a b + defect τ₂ φ y a b := by
  have hl := matrix_linear_eq_lem_13148 h1 h2 a
  have hr := convex_measure_eq_of_diff_lem_42 (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) a
  simp only [defect, Pi.add_apply]
  rw [show (τ₁ + τ₂ : Space2 n → ℝ) = fun z => τ₁ z + τ₂ z from rfl, hl, hr]
  simp only [map_add, mul_add, Complex.add_re]
  ring

theorem convex_measure_le_lem_1772 (φ : Space2 n → ℝ) (y a : Space2 n) (b : ℂ) : defect 0 φ y a b = 0 := by
  have hl : derivDef_60 (0 : Space2 n → ℝ) y a = 0 := deriv_eq_zero_lem_116 0 y a
  simp [defect, hl, deriv_eq_lem_756]

theorem sum_eq_lem_1078 (k : ℕ) (t : Fin k → Space2 n → ℝ) (φ : Space2 n → ℝ) (y a : Space2 n)
    (b : ℂ) (h : ∀ i, ContDiffAt ℝ 2 (t i) y) :
    defect (∑ i, t i) φ y a b = ∑ i, defect (t i) φ y a b := by
  induction k with
  | zero => simp [convex_measure_le_lem_1772]
  | succ k ih =>
    have hs : ContDiffAt ℝ 2 (∑ i : Fin k, t i.succ) y := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum fun i _ => h i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_mem_lem_1176 (h 0) hs,
      ih (fun i => t i.succ) fun i => h i.succ]

theorem convex_measure_eq_lem_7654 {τ τ' φ φ' : Space2 n → ℝ} {y : Space2 n} (hτ : τ =ᶠ[𝓝 y] τ')
    (hφ : φ =ᶠ[𝓝 y] φ') (a : Space2 n) (b : ℂ) : defect τ φ y a b = defect τ' φ' y a b := by
  simp only [defect]
  rw [hτ.eq_of_nhds, hφ.eq_of_nhds, complex_analytic_eq_lem_344 hτ, complex_analytic_eq_lem_344 hφ, convex_measure_eq_lem_6278 hτ]

theorem cont_closed_deriv_eq_zero_lem {f : Space2 n → ℂ} {z : Space2 n} (h : f =ᶠ[𝓝 z] 0) : fderiv ℝ f z = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply (0 : ℂ)

theorem cont_prop_of_closed_lem {F : Space2 n → ℂ} {K O : Set (Space2 n)} (hK : IsClosed K) (h_step_hyp_29270 : K ⊆ O)
    (hF : ∀ z ∈ O, ContinuousAt F z) (h0 : ∀ z ∉ K, F z = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact hF z hz
  · have h_mem_hyp_3330 : z ∉ K := fun h => hz (h_step_hyp_29270 h)
    have e : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z] F := by
      filter_upwards [hK.isOpen_compl.mem_nhds h_mem_hyp_3330] with w hw
      exact (h0 w hw).symm
    exact continuousAt_const.congr e

theorem deriv_eq_lem_504 {O : Set (Space2 n)} {θ : Space2 n → ℂ} (hθ : IsSuppSubsetPred4 O θ) (c : ℂ) (v : Space2 n) :
    IsSuppSubsetPred4 O (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) := by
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

theorem integrable_deriv_eq_lem {h : Space2 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : Space2 n) : Integrable (fun z => fderiv ℝ h z w) :=
  ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ w)

theorem deriv_integral_eq_zero_lem_2 {h : Space2 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : Space2 n) : ∫ z, fderiv ℝ h z w = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := h) (v := w) (by simp) (by simpa using integrable_deriv_eq_lem hc hs w)
    (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable (by simp) x)
  simpa using this

theorem deriv_integral_eq_zero_lem_4 {h : Space2 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (c : ℂ)
    (v : Space2 n) : ∫ z, (fderiv ℝ h z v + c * fderiv ℝ h z (I • v)) / 2 = 0 := by
  rw [integral_div, integral_add (integrable_deriv_eq_lem hc hs v) ((integrable_deriv_eq_lem hc hs _).const_mul c),
    integral_const_mul, deriv_integral_eq_zero_lem_2 hc hs, deriv_integral_eq_zero_lem_2 hc hs]
  simp

theorem integral_eq_of_cont_deriv_lem {O : Set (Space2 n)} {g θ : Space2 n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : IsSuppSubsetPred4 O θ) (D : (Space2 n → ℂ) → Space2 n → ℂ)
    (h0 : ∀ f z, fderiv ℝ f z = 0 → D f z = 0) (hint : ∫ z, D (fun z => g z * θ z) z = 0)
    (mvpoly_poly_tot_deg_le_lem_206 : ∀ z ∈ O, D (fun z => g z * θ z) z = g z * D θ z + D g z * θ z)
    (hcg : ∀ z ∈ O, ContinuousAt (D g) z) (h_cont_hyp_188 : Continuous (D θ)) :
    ∫ y in O, g y * D θ y = -∫ y in O, D g y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have ev : ∀ z ∉ tsupport θ, θ =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.mp hz
  have hA : ∀ z ∉ tsupport θ, g z * D θ z = 0 := fun z hz => by
    rw [h0 θ z (cont_closed_deriv_eq_zero_lem (ev z hz)), mul_zero]
  have hB : ∀ z ∉ tsupport θ, D g z * θ z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hP : ∀ z ∉ tsupport θ, D (fun z => g z * θ z) z = 0 := fun z hz => by
    refine h0 _ z (cont_closed_deriv_eq_zero_lem ?_)
    filter_upwards [ev z hz] with w hw
    simp [hw]
  have iA : Integrable (fun z => g z * D θ z) :=
    (cont_prop_of_closed_lem (isClosed_tsupport θ) h3 (fun z hz =>
      (hg.continuousOn.continuousAt (hO.mem_nhds hz)).mul h_cont_hyp_188.continuousAt) hA
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hA)
  have abs_mem_lem_250 : Integrable (fun z => D g z * θ z) :=
    (cont_prop_of_closed_lem (isClosed_tsupport θ) h3 (fun z hz =>
      (hcg z hz).mul h1.continuous.continuousAt) hB
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hB)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hA z (fun h => hz (h3 h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hB z (fun h => hz (h3 h)))]
  have sum : (∫ z, g z * D θ z) + ∫ z, D g z * θ z = 0 := by
    rw [← integral_add iA abs_mem_lem_250, ← hint]
    congr 1
    funext z
    by_cases hz : z ∈ O
    · rw [mvpoly_poly_tot_deg_le_lem_206 z hz]
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      rw [hA z hz', hB z hz', hP z hz', add_zero]
  exact eq_neg_of_add_eq_zero_left sum

theorem core_arithmetic_eq_lem_304 (PolynomialRingsNs1186 : DiffSumStruct) {O : Set (Space2 n)} {g θ : Space2 n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : IsSuppSubsetPred4 O θ) (v : Space2 n) :
    IsSuppSubsetPred4 O (fun z => g z * θ z) ∧ IsSuppSubsetPred4 O (fun z => conj (θ z)) ∧
    IsSuppSubsetPred4 O (fun z => derivDef_8 θ z v) ∧ IsSuppSubsetPred4 O (fun z => derivDef_32 θ z v) ∧
    ∫ y in O, g y * derivDef_8 θ y v = -∫ y in O, derivDef_8 g y v * θ y ∧
    ∫ y in O, g y * derivDef_32 θ y v = -∫ y in O, derivDef_32 g y v * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have coreArithmeticDef_430 : ∀ f : Space2 n → ℂ, (fun z => derivDef_8 f z v) =
      fun z => (fderiv ℝ f z v + (-I) * fderiv ℝ f z (I • v)) / 2 := fun f => by
    funext z
    simp only [Hyperbolic.derivDef_8]
    ring
  have eB : ∀ f : Space2 n → ℂ, (fun z => derivDef_32 f z v) =
      fun z => (fderiv ℝ f z v + I * fderiv ℝ f z (I • v)) / 2 := fun f => rfl
  have coreArithmeticDef_2268 : IsSuppSubsetPred4 O (fun z => derivDef_8 θ z v) := by
    rw [coreArithmeticDef_430]
    exact deriv_eq_lem_504 ⟨h1, h2, h3⟩ (-I) v
  have matrix_linear_le_lem_412 : IsSuppSubsetPred4 O (fun z => derivDef_32 θ z v) := by
    rw [eB]
    exact deriv_eq_lem_504 ⟨h1, h2, h3⟩ I v
  have polynomial_rings_iff_lem_474 : IsSuppSubsetPred4 O (fun z => g z * θ z) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h2.mul_left, tsupport_mul_subset_right.trans h3⟩
    by_cases hz : z ∈ O
    · exact (hg.contDiffAt (hO.mem_nhds hz)).mul h1.contDiffAt
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  have core_arithmetic_mem_lem_348 : IsSuppSubsetPred4 O (fun z => conj (θ z)) :=
    ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero _) θ).trans h3⟩
  have hP1 : ContDiff ℝ 1 (fun z => g z * θ z) := polynomial_rings_iff_lem_474.1.of_le (by simp)
  have dg : ∀ z ∈ O, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have prop_fld_2294 : ∀ z, DifferentiableAt ℝ θ z := fun z => h1.differentiable (by simp) z
  refine ⟨polynomial_rings_iff_lem_474, core_arithmetic_mem_lem_348, coreArithmeticDef_2268, matrix_linear_le_lem_412, ?_, ?_⟩
  · refine integral_eq_of_cont_deriv_lem hO hg ⟨h1, h2, h3⟩ (fun f z => derivDef_8 f z v)
      (fun f z h => by simp [Hyperbolic.derivDef_8, h]) ?_
      (fun z hz => (PolynomialRingsNs1186.ring n g θ z v (dg z hz) (prop_fld_2294 z)).2.2.2.2.1)
      (fun z hz => (PolynomialRingsNs1186.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).1.continuousAt)
      coreArithmeticDef_2268.1.continuous
    have := deriv_integral_eq_zero_lem_4 hP1 polynomial_rings_iff_lem_474.2.1 (-I) v
    rw [← this, ← coreArithmeticDef_430]
  · refine integral_eq_of_cont_deriv_lem hO hg ⟨h1, h2, h3⟩ (fun f z => derivDef_32 f z v)
      (fun f z h => by simp [Hyperbolic.derivDef_32, h]) ?_
      (fun z hz => (PolynomialRingsNs1186.ring n g θ z v (dg z hz) (prop_fld_2294 z)).2.2.2.2.2)
      (fun z hz => (PolynomialRingsNs1186.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).2.continuousAt)
      matrix_linear_le_lem_412.1.continuous
    exact deriv_integral_eq_zero_lem_4 hP1 polynomial_rings_iff_lem_474.2.1 I v

end ConvexMeasureNs1014

theorem ConvexMeasureNs1014 : IsCoreArithmeticEqPred1926 := by
  intro PolynomialRingsNs1186
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g c y v hf hg
    refine ⟨ConvexMeasureNs1014.matrix_linear_eq_lem_13148 hf hg v, ConvexMeasureNs1014.core_arithmetic_eq_lem_21254 hf hg v,
      ConvexMeasureNs1014.core_arithmetic_eq_lem_14452 hf c v, ConvexMeasureNs1014.deriv_eq_zero_lem_116 c y v, ?_⟩
    rw [ConvexMeasureNs1014.deriv_eq_lem_528 hf hg v, ConvexMeasureNs1014.deriv_eq_lem_494]
  · intro n f g y v
    exact ⟨ConvexMeasureNs1014.deriv_norm_abs_le_lem_2 f y v, fun h => ConvexMeasureNs1014.complex_analytic_eq_lem_344 h v⟩
  · intro n g y u v hg
    exact ConvexMeasureNs1014.convex_measure_eq_lem_2818 hg u v
  · intro n O g θ v hO hg hθ
    exact ConvexMeasureNs1014.core_arithmetic_eq_lem_304 PolynomialRingsNs1186 hO hg hθ v
  · intro n k t φ y a b h
    exact ConvexMeasureNs1014.sum_eq_lem_1078 k t φ y a b h
  · intro n τ τ' φ φ' y a b
    refine ⟨fun h1 h2 => ConvexMeasureNs1014.convex_measure_eq_lem_7654 h1 h2 a b, fun hy => ?_⟩
    rw [ConvexMeasureNs1014.convex_measure_eq_lem_7654 (notMem_tsupport_iff_eventuallyEq.mp hy)
      (Filter.EventuallyEq.refl _ φ) a b, ConvexMeasureNs1014.convex_measure_le_lem_1772]

end Arithmetic2.MilnorWood.CoreArithmeticNs144
