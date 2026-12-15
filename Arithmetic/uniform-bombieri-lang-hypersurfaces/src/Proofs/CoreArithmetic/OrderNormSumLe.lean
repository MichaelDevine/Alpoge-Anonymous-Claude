import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Complex Filter Topology

namespace Arithmetic2.MilnorWood.Order

variable {ι : Type}

private theorem norm_sum_le_lem_84 (x y : lp (fun _ : ι => ℂ) 2) (s : Finset ι) :
    ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := by
  have hx := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
  have hy := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx hy
  calc ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ √(∑ i ∈ s, ‖x i‖ ^ 2) * √(∑ i ∈ s, ‖y i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ √(‖x‖ ^ 2) * √(‖y‖ ^ 2) := by gcongr
    _ = ‖x‖ * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem core_arithmetic_eq_lem_21426 (x y : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i => (starRingEnd ℂ (x i) * y i).re) 1 := by
  have hs : Summable fun i => ‖x i‖ * ‖y i‖ :=
    summable_of_sum_le (fun i => by positivity) (norm_sum_le_lem_84 x y)
  refine (memℓp_gen_iff (by norm_num)).2 ?_
  refine hs.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private def coreArithmeticDef_1660 :
    lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 1 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ⟨_, core_arithmetic_eq_lem_21426 x y⟩)
      (fun x₁ x₂ y => lp.ext <| funext fun i => by simp [add_mul]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_assoc])
      (fun x y₁ y₂ => lp.ext <| funext fun i => by simp [mul_add]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_left_comm]))
    1 fun x y => by
      refine lp.norm_le_of_forall_sum_le (p := 1) (by norm_num) (by positivity) fun s => ?_
      simp only [ENNReal.toReal_one, Real.rpow_one, one_mul]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (norm_sum_le_lem_84 x y s)
      simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private theorem core_arithmetic_eq_lem_5488 (x y : lp (fun _ : ι => ℂ) 2) (i : ι) :
    coreArithmeticDef_1660 x y i = (starRingEnd ℂ (x i) * y i).re := rfl

private def normDef_12 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) : lp (fun _ : ι => ℝ) 1 :=
  (‖Φ w‖ ^ 2)⁻¹ • coreArithmeticDef_1660 (Φ w) (Φ w)

private theorem norm_eq_lem_192 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) (i : ι) :
    normDef_12 Φ w i = ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := by
  rw [normDef_12, lp.coeFn_smul, Pi.smul_apply, core_arithmetic_eq_lem_5488, Complex.conj_mul', smul_eq_mul,
    mul_comm]
  norm_cast

private theorem deriv_norm_eq_of_has_deriv_lem (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) (v : ℂ) (i : ι) :
    fderiv ℝ (normDef_12 Φ) t v i = 2 / ‖Φ t‖ ^ 2 *
      (v * (starRingEnd ℂ (Φ t i) * (D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i))).re := by
  have h_step_hyp_48670 : HasFDerivAt Φ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) D).restrictScalars ℝ) t :=
    hΦ.hasFDerivAt.restrictScalars ℝ
  have hF := h_step_hyp_48670.norm_sq
  have h_mem_hyp_4092 : ‖Φ t‖ ^ 2 ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv h_mem_hyp_4092).comp_hasFDerivAt t hF
  have hP : HasFDerivAt (normDef_12 Φ) _ t :=
    hinv.smul ((coreArithmeticDef_1660.hasFDerivAt.comp t h_step_hyp_48670).clm_apply h_step_hyp_48670)
  have hi := (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i).hasFDerivAt.comp t hP
  have h_inj_hyp_114 : HasDerivAt (fun w => Φ w i) (D i) t :=
    (lp.evalCLM ℂ (E := fun _ : ι => ℂ) (p := 2) i).hasFDerivAt.comp_hasDerivAt t hΦ
  have hq := (h_inj_hyp_114.hasFDerivAt.restrictScalars ℝ).norm_sq.mul hinv
  have h_eq_hyp_9734 : (⇑(lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) ∘ normDef_12 Φ) =
      fun w => ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := funext fun w => norm_eq_lem_192 Φ w i
  rw [h_eq_hyp_9734] at hi
  have key := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hi.unique hq)
  change (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) (fderiv ℝ (normDef_12 Φ) t v) = _
  rw [hP.fderiv]
  refine key.trans ?_
  have core_arithmetic_prop_lem_2620 : inner ℝ (Φ t) (v • D) = (v * inner ℂ (Φ t) D).re := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← inner_smul_right]
    exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) _ _).symm
  set F := ‖Φ t‖ ^ 2 with h_step_hyp_33128
  simp
  rw [core_arithmetic_prop_lem_2620, ← h_step_hyp_33128]
  generalize inner ℂ (Φ t) D = μ
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  ring

private theorem deriv_norm_le_of_has_deriv_lem (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) {L : ℝ}
    (hL : L * ‖Φ t‖ ^ 2 = 4 * ‖D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t‖ ^ 2)
    (A : Finset ι) :
    (∑ i ∈ A, ‖(⟨fderiv ℝ (normDef_12 Φ) t 1 i, fderiv ℝ (normDef_12 Φ) t I i⟩ : ℂ)‖) ^ 2 ≤ L := by
  have hF : 0 < ‖Φ t‖ := norm_pos_iff.2 h0
  have hgi : ∀ i, (D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t) i =
      D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i := fun i => rfl
  set g := D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t with hg
  have h_abs_hyp_36 : ∀ i, ‖(⟨fderiv ℝ (normDef_12 Φ) t 1 i, fderiv ℝ (normDef_12 Φ) t I i⟩ : ℂ)‖ =
      2 / ‖Φ t‖ ^ 2 * (‖Φ t i‖ * ‖g i‖) := by
    intro i
    rw [deriv_norm_eq_of_has_deriv_lem Φ hΦ h0, deriv_norm_eq_of_has_deriv_lem Φ hΦ h0, ← hgi]
    have hc : ‖starRingEnd ℂ (Φ t i) * g i‖ = ‖Φ t i‖ * ‖g i‖ := by
      rw [norm_mul, Complex.norm_conj]
    rw [← hc]
    generalize starRingEnd ℂ (Φ t i) * g i = c
    have hs : (0 : ℝ) ≤ 2 / ‖Φ t‖ ^ 2 := by positivity
    generalize 2 / ‖Φ t‖ ^ 2 = s at hs ⊢
    have mvpoly_poly_supp_mem_lem_114 : (⟨s * (1 * c).re, s * (I * c).re⟩ : ℂ) = (s : ℂ) * starRingEnd ℂ c := by
      apply Complex.ext <;> simp
    rw [mvpoly_poly_supp_mem_lem_114, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hs]
  have hsum : ∑ i ∈ A, ‖(⟨fderiv ℝ (normDef_12 Φ) t 1 i, fderiv ℝ (normDef_12 Φ) t I i⟩ : ℂ)‖ ≤
      2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖) := by
    rw [Finset.sum_congr rfl fun i _ => h_abs_hyp_36 i, ← Finset.mul_sum]
    gcongr
    exact norm_sum_le_lem_84 _ _ A
  have hnn : 0 ≤ ∑ i ∈ A, ‖(⟨fderiv ℝ (normDef_12 Φ) t 1 i, fderiv ℝ (normDef_12 Φ) t I i⟩ : ℂ)‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  calc _ ≤ (2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖)) ^ 2 := pow_le_pow_left₀ hnn hsum 2
    _ = 4 * ‖g‖ ^ 2 / ‖Φ t‖ ^ 2 := by field_simp; ring
    _ = L := by rw [← hL]; field_simp

theorem core_arithmetic_eq_lem_21314 : IsCoreArithmeticEqPred1998 := by
  intro h_ideal_hyp_96 hLog ι O f hf hz
  obtain ⟨Φ, h_step_hyp_29972, hΦ⟩ := h_ideal_hyp_96 ι O f hf
  have hO : IsOpen O := hf.1
  have coeff_ne_zero_of_val_lem : ∀ t ∈ O, Φ t ≠ 0 := by
    intro t ht h
    obtain ⟨i, hi⟩ := hz t ht
    exact hi (by rw [← (hΦ t ht).1 i, h]; rfl)
  have hpos : ∀ t ∈ O, ‖Φ t‖ ^ 2 ≠ 0 := fun t ht => by
    have := norm_pos_iff.2 (coeff_ne_zero_of_val_lem t ht)
    positivity
  have hsq : ∀ t ∈ O, normSumDef_10 f t = ‖Φ t‖ ^ 2 := fun t ht => (hΦ t ht).2.symm
  have h_cont_hyp_42 : ContDiffOn ℝ 2 Φ O := (h_step_hyp_29972.contDiffOn hO).restrict_scalars ℝ
  have hFc : ContDiffOn ℝ 2 (fun w => ‖Φ w‖ ^ 2) O := (contDiff_norm_sq ℝ).comp_contDiffOn h_cont_hyp_42
  have diff_on_diff_exists_lem_8 : ContDiffOn ℝ 2 (fun t => Real.log (normSumDef_10 f t)) O :=
    (hFc.log hpos).congr fun t ht => by simp only [hsq t ht]
  refine ⟨diff_on_diff_exists_lem_8, normDef_12 Φ, ?_, fun t ht => ⟨fun i => ?_, ?_, fun A => ?_⟩⟩
  · exact (hFc.inv hpos).smul ((coreArithmeticDef_1660.contDiff.comp_contDiffOn h_cont_hyp_42).clm_apply h_cont_hyp_42)
  · rw [norm_eq_lem_192, normDef_24, hsq t ht, (hΦ t ht).1 i, div_eq_mul_inv]
  · have hs := lp.hasSum_norm (p := 2) (by norm_num) (Φ t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
    have hs' := hs.div_const (‖Φ t‖ ^ 2)
    rw [div_self (hpos t ht)] at hs'
    convert hs' using 1
    funext i
    rw [normDef_24, hsq t ht, (hΦ t ht).1 i]
  · have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun w => Real.log (normSumDef_10 f w)) =ᶠ[𝓝 t] fun w => Real.log (‖Φ w‖ ^ 2) :=
      Filter.eventually_of_mem (hO.mem_nhds ht) fun w hw => by simp only [hsq w hw]
    have h_deriv_sum_hyp_4 : derivDef_38 (fun w => Real.log (normSumDef_10 f w)) t = derivDef_38 (fun w => Real.log (‖Φ w‖ ^ 2)) t := by
      simp only [derivDef_38, matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv.fderiv_eq]
    rw [h_deriv_sum_hyp_4]
    exact deriv_norm_le_of_has_deriv_lem Φ
      (h_step_hyp_29972.differentiableAt (hO.mem_nhds ht)).hasDerivAt (coeff_ne_zero_of_val_lem t ht)
      (hLog _ Φ t (h_step_hyp_29972.analyticAt (hO.mem_nhds ht)) (coeff_ne_zero_of_val_lem t ht)).2 A

end Arithmetic2.MilnorWood.Order
