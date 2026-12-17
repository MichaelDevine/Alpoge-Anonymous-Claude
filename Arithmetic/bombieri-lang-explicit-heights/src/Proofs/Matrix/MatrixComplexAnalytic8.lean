import Proofs.General.AuxLemmas407

noncomputable section

open Complex Filter Topology

namespace aux_sym_5167.AuxNs5459

variable {n : ℕ}

private def complexDef_216 (B : AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) (u w : AuxStruct22 n) : ℂ :=
  ((B u w + B (I • u) (I • w) : ℝ) : ℂ) / 4 + I * ((B (I • u) w - B u (I • w) : ℝ) : ℂ) / 4

private theorem eq_of_complex_lem_143 (c : ℂ) (u : AuxStruct22 n) :
    c • u = c.re • u + c.im • (I • u) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp; ring

private theorem aux_eq_lem_9307 (B : AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) (u₁ aux_sym_2424 w : AuxStruct22 n) :
    complexDef_216 B (u₁ + aux_sym_2424) w = complexDef_216 B u₁ w + complexDef_216 B aux_sym_2424 w := by
  simp only [complexDef_216, smul_add, map_add, add_apply]
  push_cast; ring

private theorem aux_eq_lem_9557 (B : AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) (u w₁ w₂ : AuxStruct22 n) :
    complexDef_216 B u (w₁ + w₂) = complexDef_216 B u w₁ + complexDef_216 B u w₂ := by
  simp only [complexDef_216, smul_add, map_add]
  push_cast; ring

private theorem complex_eq_lem_116 (B : AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) (c : ℂ) (u w : AuxStruct22 n) :
    complexDef_216 B (c • u) w = (starRingEnd ℂ) c * complexDef_216 B u w := by
  have h1 := eq_of_complex_lem_143 c u
  have h2 : I • (c • u) = c.re • (I • u) + (-c.im) • u := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [complexDef_216, complexDef_216, h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem eq_of_complex_lem_267 (B : AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) (c : ℂ) (u w : AuxStruct22 n) :
    complexDef_216 B u (c • w) = c * complexDef_216 B u w := by
  have h1 := eq_of_complex_lem_143 c w
  have h2 : I • (c • w) = c.re • (I • w) + (-c.im) • w := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [complexDef_216, complexDef_216, h2, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem complex_eq_lem_247 (B : AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) (hB : ∀ u w, B u w = B w u)
    (u w : AuxStruct22 n) : complexDef_216 B w u = (starRingEnd ℂ) (complexDef_216 B u w) := by
  simp only [complexDef_216]
  rw [hB w u, hB (I • w) (I • u), hB (I • w) u, hB w (I • u)]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> simp
  ring

private theorem matrix_eq_lem_241 (B : AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) (v : AuxStruct22 n) :
    complexDef_216 B v v = star v ⬝ᵥ (Matrix.of fun j k => complexDef_216 B (Pi.single j 1) (Pi.single k 1)).mulVec v := by
  have aux_sym_6589 : v = ∑ j, v j • (Pi.single j 1 : AuxStruct22 n) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  let L : AuxStruct22 n →+ ℂ := AddMonoidHom.mk' (fun u => complexDef_216 B u v) (aux_eq_lem_9307 B · · v)
  let R : AuxStruct22 n → AuxStruct22 n →+ ℂ := fun u => AddMonoidHom.mk' (complexDef_216 B u) (aux_eq_lem_9557 B u)
  have hL : complexDef_216 B v v = ∑ j, (starRingEnd ℂ) (v j) * complexDef_216 B (Pi.single j 1) v := by
    change L v = _
    conv_lhs => rw [aux_sym_6589]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => complex_eq_lem_116 B _ _ _
  have hR : ∀ j, complexDef_216 B (Pi.single j 1) v = ∑ k, v k * complexDef_216 B (Pi.single j 1) (Pi.single k 1) := by
    intro j
    change R _ v = _
    conv_lhs => rw [aux_sym_6589]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => eq_of_complex_lem_267 B _ _ _
  rw [hL]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem matrix_complex_eq_lem_40 (n : ℕ) (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n) (hf : ContDiffAt ℝ 2 f y) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ∀ v, aux_sym_3547 f y v = (star v ⬝ᵥ H.mulVec v).re := by
  set B := fderiv ℝ (fderiv ℝ f) y with h_step_18648
  have hsymm : ∀ u w, B u w = B w u := by
    have := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    exact fun u w => this u w
  refine ⟨Matrix.of fun j k => complexDef_216 B (Pi.single j 1) (Pi.single k 1), ?_, fun v => ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [complex_eq_lem_247 B hsymm]
    simp
  · rw [← matrix_eq_lem_241]
    simp [complexDef_216, aux_sym_3547, h_step_18648]

private theorem complex_deriv_eq_of_analytic_lem_2 (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E) (hf : ContDiffAt ℝ 2 f (g y)) (hg : AnalyticAt ℂ g y) :
    aux_sym_3547 (f ∘ g) y v = aux_sym_3547 f (g y) (fderiv ℂ g y v) := by
  have hfE : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f (g x) :=
    hg.continuousAt.eventually ((hf.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have h_step_5022 : ∀ᶠ x in 𝓝 y, AnalyticAt ℂ g x := hg.eventually_analyticAt
  have hD : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun x =>
      (fderiv ℝ f (g x)).comp ((fderiv ℂ g x).restrictScalars ℝ) := by
    filter_upwards [hfE, h_step_5022] with x hx hgx
    have hgd := hgx.differentiableAt
    rw [fderiv_comp x hx (hgd.restrictScalars ℝ), hgd.fderiv_restrictScalars ℝ]
  have hc : HasFDerivAt (fun x => fderiv ℝ f (g x))
      ((fderiv ℝ (fderiv ℝ f) (g y)).comp ((fderiv ℂ g y).restrictScalars ℝ)) y := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (g y) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp y (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd : HasFDerivAt (fun x => (fderiv ℂ g x).restrictScalars ℝ)
      (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).comp
        (fderiv ℂ (fderiv ℂ g) y)).restrictScalars ℝ) y :=
    (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).hasFDerivAt).comp y
      hg.fderiv.differentiableAt.hasFDerivAt).restrictScalars ℝ
  unfold aux_sym_3547
  rw [hD.fderiv_eq.trans (hc.clm_comp hd).fderiv]
  simp [smul_smul]
  ring

private theorem complex_deriv_lem_175 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ)
    (f : E → ℝ) (y v : E) (hf : ContDiffAt ℝ 2 f y) (hχ : ContDiffAt ℝ 2 χ (f y)) :
    aux_sym_3547 (χ ∘ f) y v =
      deriv χ (f y) * aux_sym_3547 f y v + deriv (deriv χ) (f y) * ‖aux_sym_310 (fun z => (f z : ℂ)) y v‖ ^ 2 := by
  have h_step_24591 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have h_step_20731 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ χ (f x) :=
    hf.continuousAt.eventually ((hχ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num))
  have heq : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 y] fun x => deriv χ (f x) • fderiv ℝ f x := by
    filter_upwards [h_step_24591, h_step_20731] with x hx hx'
    exact (hx'.hasDerivAt.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_step_9146 : DifferentiableAt ℝ (deriv χ) (f y) := by
    have h1 := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun x => deriv χ (f x)) (deriv (deriv χ) (f y) • fderiv ℝ f y) y :=
    h_step_9146.hasDerivAt.comp_hasFDerivAt y (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (χ ∘ f)) y = deriv χ (f y) • fderiv ℝ (fderiv ℝ f) y +
      (deriv (deriv χ) (f y) • fderiv ℝ f y).smulRight (fderiv ℝ f y) := by
    rw [heq.fderiv_eq]
    exact (hc.smul hd.hasFDerivAt).fderiv
  have h_step_25383 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hn : ‖aux_sym_310 (fun z => (f z : ℂ)) y v‖ ^ 2 =
      ((fderiv ℝ f y v) ^ 2 + (fderiv ℝ f y (I • v)) ^ 2) / 4 := by
    rw [aux_sym_310, h_step_25383, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hn, aux_sym_3547, aux_sym_3547, h2]
  simp
  ring

private def complexSumDef_19 (n : ℕ) : AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (AuxStruct22 n) ℂ ℝ).flip
    (ContinuousLinearMap.proj (R := ℝ) i)).comp ((innerSL ℝ (E := ℂ)).comp (ContinuousLinearMap.proj (R := ℝ) i))

private theorem sum_eq_lem_483 (n : ℕ) (y v : AuxStruct22 n) :
    complexSumDef_19 n y v = ∑ i, 2 * inner ℝ (y i) (v i) := by
  simp [complexSumDef_19]

private theorem deriv_lem_37 (n : ℕ) (y : AuxStruct22 n) : HasFDerivAt aux_sym_1914 (complexSumDef_19 n y) y := by
  have h : HasFDerivAt (fun z : AuxStruct22 n => ∑ i, ‖z i‖ ^ 2)
      (∑ i : Fin n, (2 • innerSL ℝ (y i)).comp (ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ => by
      have := (hasStrictFDerivAt_norm_sq (y i)).hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt
      exact this
  refine (show HasFDerivAt aux_sym_1914 _ y from h).congr_fderiv ?_
  ext v
  simp [complexSumDef_19, mul_add]

private theorem complex_eq_lem_167 (n : ℕ) (y v : AuxStruct22 n) :
    aux_sym_3547 aux_sym_1914 y v = aux_sym_1914 v ∧ aux_sym_310 (fun z => (aux_sym_1914 z : ℂ)) y v = star y ⬝ᵥ v := by
  have hd : fderiv ℝ aux_sym_1914 = complexSumDef_19 n := funext fun z => (deriv_lem_37 n z).fderiv
  constructor
  · rw [aux_sym_3547, hd, ContinuousLinearMap.fderiv, sum_eq_lem_483, sum_eq_lem_483, aux_sym_1914]
    simp only [real_inner_self_eq_norm_sq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hc : fderiv ℝ (fun z => (aux_sym_1914 z : ℂ)) y = ofRealCLM.comp (complexSumDef_19 n y) :=
      (ofRealCLM.hasFDerivAt.comp y (deriv_lem_37 n y)).fderiv
    rw [aux_sym_310, hc]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, sum_eq_lem_483, dotProduct,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.inner, RCLike.star_def]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;> simp <;> ring

theorem aux_lem_4681 : matrixComplexAnalyticDef_2 :=
  ⟨matrix_complex_eq_lem_40, complex_deriv_eq_of_analytic_lem_2, complex_deriv_lem_175, complex_eq_lem_167⟩

end aux_sym_5167.AuxNs5459
