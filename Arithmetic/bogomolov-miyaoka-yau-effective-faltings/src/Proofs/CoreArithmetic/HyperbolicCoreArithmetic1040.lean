import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Complex Filter Topology

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}

private def coreArithmeticDef_1040 (B : Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) (u w : Space2 n) : ℂ :=
  ((B u w + B (I • u) (I • w) : ℝ) : ℂ) / 4 + I * ((B (I • u) w - B u (I • w) : ℝ) : ℂ) / 4

private theorem core_arithmetic_eq_lem_3332 (c : ℂ) (u : Space2 n) :
    c • u = c.re • u + c.im • (I • u) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp; ring

private theorem core_arithmetic_eq_lem_14432 (B : Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) (u₁ tensorLiouvilleDef_56 w : Space2 n) :
    coreArithmeticDef_1040 B (u₁ + tensorLiouvilleDef_56) w = coreArithmeticDef_1040 B u₁ w + coreArithmeticDef_1040 B tensorLiouvilleDef_56 w := by
  simp only [coreArithmeticDef_1040, smul_add, map_add, add_apply]
  push_cast; ring

private theorem core_arithmetic_eq_lem_14836 (B : Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) (u w₁ w₂ : Space2 n) :
    coreArithmeticDef_1040 B u (w₁ + w₂) = coreArithmeticDef_1040 B u w₁ + coreArithmeticDef_1040 B u w₂ := by
  simp only [coreArithmeticDef_1040, smul_add, map_add]
  push_cast; ring

private theorem core_arithmetic_eq_lem_3524 (B : Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) (c : ℂ) (u w : Space2 n) :
    coreArithmeticDef_1040 B (c • u) w = (starRingEnd ℂ) c * coreArithmeticDef_1040 B u w := by
  have h1 := core_arithmetic_eq_lem_3332 c u
  have h2 : I • (c • u) = c.re • (I • u) + (-c.im) • u := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [coreArithmeticDef_1040, coreArithmeticDef_1040, h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem core_arithmetic_eq_lem_6574 (B : Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) (c : ℂ) (u w : Space2 n) :
    coreArithmeticDef_1040 B u (c • w) = c * coreArithmeticDef_1040 B u w := by
  have h1 := core_arithmetic_eq_lem_3332 c w
  have h2 : I • (c • w) = c.re • (I • w) + (-c.im) • w := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [coreArithmeticDef_1040, coreArithmeticDef_1040, h2, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem core_arithmetic_eq_lem_7950 (B : Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) (hB : ∀ u w, B u w = B w u)
    (u w : Space2 n) : coreArithmeticDef_1040 B w u = (starRingEnd ℂ) (coreArithmeticDef_1040 B u w) := by
  simp only [coreArithmeticDef_1040]
  rw [hB w u, hB (I • w) (I • u), hB (I • w) u, hB w (I • u)]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> simp
  ring

private theorem matrix_eq_lem_2094 (B : Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) (v : Space2 n) :
    coreArithmeticDef_1040 B v v = star v ⬝ᵥ (Matrix.of fun j k => coreArithmeticDef_1040 B (Pi.single j 1) (Pi.single k 1)).mulVec v := by
  have core_arithmetic_eq_lem_15176 : v = ∑ j, v j • (Pi.single j 1 : Space2 n) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  let L : Space2 n →+ ℂ := AddMonoidHom.mk' (fun u => coreArithmeticDef_1040 B u v) (core_arithmetic_eq_lem_14432 B · · v)
  let R : Space2 n → Space2 n →+ ℂ := fun u => AddMonoidHom.mk' (coreArithmeticDef_1040 B u) (core_arithmetic_eq_lem_14836 B u)
  have hL : coreArithmeticDef_1040 B v v = ∑ j, (starRingEnd ℂ) (v j) * coreArithmeticDef_1040 B (Pi.single j 1) v := by
    change L v = _
    conv_lhs => rw [core_arithmetic_eq_lem_15176]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => core_arithmetic_eq_lem_3524 B _ _ _
  have hR : ∀ j, coreArithmeticDef_1040 B (Pi.single j 1) v = ∑ k, v k * coreArithmeticDef_1040 B (Pi.single j 1) (Pi.single k 1) := by
    intro j
    change R _ v = _
    conv_lhs => rw [core_arithmetic_eq_lem_15176]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => core_arithmetic_eq_lem_6574 B _ _ _
  rw [hL]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem matrix_eq_lem_2362 (n : ℕ) (f : Space2 n → ℝ) (y : Space2 n) (hf : ContDiffAt ℝ 2 f y) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ∀ v, derivDef_60 f y v = (star v ⬝ᵥ H.mulVec v).re := by
  set B := fderiv ℝ (fderiv ℝ f) y with h_step_hyp_21066
  have hsymm : ∀ u w, B u w = B w u := by
    have := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    exact fun u w => this u w
  refine ⟨Matrix.of fun j k => coreArithmeticDef_1040 B (Pi.single j 1) (Pi.single k 1), ?_, fun v => ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [core_arithmetic_eq_lem_7950 B hsymm]
    simp
  · rw [← matrix_eq_lem_2094]
    simp [coreArithmeticDef_1040, derivDef_60, h_step_hyp_21066]

private theorem deriv_eq_lem_198 (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E) (hf : ContDiffAt ℝ 2 f (g y)) (hg : AnalyticAt ℂ g y) :
    derivDef_60 (f ∘ g) y v = derivDef_60 f (g y) (fderiv ℂ g y v) := by
  have hfE : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f (g x) :=
    hg.continuousAt.eventually ((hf.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have h_le_hyp_1368 : ∀ᶠ x in 𝓝 y, AnalyticAt ℂ g x := hg.eventually_analyticAt
  have hD : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun x =>
      (fderiv ℝ f (g x)).comp ((fderiv ℂ g x).restrictScalars ℝ) := by
    filter_upwards [hfE, h_le_hyp_1368] with x hx hgx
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
  unfold derivDef_60
  rw [hD.fderiv_eq.trans (hc.clm_comp hd).fderiv]
  simp [smul_smul]
  ring

private theorem deriv_norm_eq_lem_8 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ)
    (f : E → ℝ) (y v : E) (hf : ContDiffAt ℝ 2 f y) (hχ : ContDiffAt ℝ 2 χ (f y)) :
    derivDef_60 (χ ∘ f) y v =
      deriv χ (f y) * derivDef_60 f y v + deriv (deriv χ) (f y) * ‖derivDef_8 (fun z => (f z : ℂ)) y v‖ ^ 2 := by
  have h_diff_eventually_hyp_2 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have h_diff_eventually_hyp : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ χ (f x) :=
    hf.continuousAt.eventually ((hχ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num))
  have heq : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 y] fun x => deriv χ (f x) • fderiv ℝ f x := by
    filter_upwards [h_diff_eventually_hyp_2, h_diff_eventually_hyp] with x hx hx'
    exact (hx'.hasDerivAt.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_diff_hyp_24 : DifferentiableAt ℝ (deriv χ) (f y) := by
    have h1 := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun x => deriv χ (f x)) (deriv (deriv χ) (f y) • fderiv ℝ f y) y :=
    h_diff_hyp_24.hasDerivAt.comp_hasFDerivAt y (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (χ ∘ f)) y = deriv χ (f y) • fderiv ℝ (fderiv ℝ f) y +
      (deriv (deriv χ) (f y) • fderiv ℝ f y).smulRight (fderiv ℝ f y) := by
    rw [heq.fderiv_eq]
    exact (hc.smul hd.hasFDerivAt).fderiv
  have h_step_hyp_28732 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hn : ‖derivDef_8 (fun z => (f z : ℂ)) y v‖ ^ 2 =
      ((fderiv ℝ f y v) ^ 2 + (fderiv ℝ f y (I • v)) ^ 2) / 4 := by
    rw [derivDef_8, h_step_hyp_28732, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hn, derivDef_60, derivDef_60, h2]
  simp
  ring

private def contSumDef_2 (n : ℕ) : Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (Space2 n) ℂ ℝ).flip
    (ContinuousLinearMap.proj (R := ℝ) i)).comp ((innerSL ℝ (E := ℂ)).comp (ContinuousLinearMap.proj (R := ℝ) i))

private theorem sum_eq_lem_1408 (n : ℕ) (y v : Space2 n) :
    contSumDef_2 n y v = ∑ i, 2 * inner ℝ (y i) (v i) := by
  simp [contSumDef_2]

private theorem cont_norm_sum_eq_lem_2 (n : ℕ) (y : Space2 n) : HasFDerivAt matrixNormSumDef (contSumDef_2 n y) y := by
  have h : HasFDerivAt (fun z : Space2 n => ∑ i, ‖z i‖ ^ 2)
      (∑ i : Fin n, (2 • innerSL ℝ (y i)).comp (ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ => by
      have := (hasStrictFDerivAt_norm_sq (y i)).hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt
      exact this
  refine (show HasFDerivAt matrixNormSumDef _ y from h).congr_fderiv ?_
  ext v
  simp [contSumDef_2, mul_add]

private theorem core_arithmetic_eq_lem_5336 (n : ℕ) (y v : Space2 n) :
    derivDef_60 matrixNormSumDef y v = matrixNormSumDef v ∧ derivDef_8 (fun z => (matrixNormSumDef z : ℂ)) y v = star y ⬝ᵥ v := by
  have hd : fderiv ℝ matrixNormSumDef = contSumDef_2 n := funext fun z => (cont_norm_sum_eq_lem_2 n z).fderiv
  constructor
  · rw [derivDef_60, hd, ContinuousLinearMap.fderiv, sum_eq_lem_1408, sum_eq_lem_1408, matrixNormSumDef]
    simp only [real_inner_self_eq_norm_sq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hc : fderiv ℝ (fun z => (matrixNormSumDef z : ℂ)) y = ofRealCLM.comp (contSumDef_2 n y) :=
      (ofRealCLM.hasFDerivAt.comp y (cont_norm_sum_eq_lem_2 n y)).fderiv
    rw [derivDef_8, hc]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, sum_eq_lem_1408, dotProduct,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.inner, RCLike.star_def]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;> simp <;> ring

theorem core_arithmetic_eq_lem_3586 : IsMatrixExistsPred148 :=
  ⟨matrix_eq_lem_2362, deriv_eq_lem_198, deriv_norm_eq_lem_8, core_arithmetic_eq_lem_5336⟩

end Arithmetic2.Hyperbolic
