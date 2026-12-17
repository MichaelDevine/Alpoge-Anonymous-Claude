import Proofs.General.AuxLemmas772

noncomputable section

open Complex Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order

variable {ι : Type}

private theorem norm_sum_le_of_complex_lem_23 (x y : lp (fun _ : ι => ℂ) 2) (s : Finset ι) :
    ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := by
  have hx := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
  have hy := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx hy
  calc ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ √(∑ i ∈ s, ‖x i‖ ^ 2) * √(∑ i ∈ s, ‖y i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ √(‖x‖ ^ 2) * √(‖y‖ ^ 2) := by gcongr
    _ = ‖x‖ * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem complex_lem_319 (x y : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i => (starRingEnd ℂ (x i) * y i).re) 1 := by
  have hs : Summable fun i => ‖x i‖ * ‖y i‖ :=
    summable_of_sum_le (fun i => by positivity) (norm_sum_le_of_complex_lem_23 x y)
  refine (memℓp_gen_iff (by norm_num)).2 ?_
  refine hs.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private def linearMapComplexEnnrealDef :
    lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 1 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ⟨_, complex_lem_319 x y⟩)
      (fun x₁ x₂ y => lp.ext <| funext fun i => by simp [add_mul]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_assoc])
      (fun x y₁ y₂ => lp.ext <| funext fun i => by simp [mul_add]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_left_comm]))
    1 fun x y => by
      refine lp.norm_le_of_forall_sum_le (p := 1) (by norm_num) (by positivity) fun s => ?_
      simp only [ENNReal.toReal_one, Real.rpow_one, one_mul]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (norm_sum_le_of_complex_lem_23 x y s)
      simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private theorem complex_eq_lem_173 (x y : lp (fun _ : ι => ℂ) 2) (i : ι) :
    linearMapComplexEnnrealDef x y i = (starRingEnd ℂ (x i) * y i).re := rfl

private def complexNormDef_20 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) : lp (fun _ : ι => ℝ) 1 :=
  (‖Φ w‖ ^ 2)⁻¹ • linearMapComplexEnnrealDef (Φ w) (Φ w)

private theorem norm_eq_of_complex_lem_21 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) (i : ι) :
    complexNormDef_20 Φ w i = ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := by
  rw [complexNormDef_20, lp.coeFn_smul, Pi.smul_apply, complex_eq_lem_173, Complex.conj_mul', smul_eq_mul,
    mul_comm]
  norm_cast

private theorem complex_deriv_eq_lem_67 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) (v : ℂ) (i : ι) :
    fderiv ℝ (complexNormDef_20 Φ) t v i = 2 / ‖Φ t‖ ^ 2 *
      (v * (starRingEnd ℂ (Φ t i) * (D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i))).re := by
  have h_step_43071 : HasFDerivAt Φ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) D).restrictScalars ℝ) t :=
    hΦ.hasFDerivAt.restrictScalars ℝ
  have hF := h_step_43071.norm_sq
  have h_step_52576 : ‖Φ t‖ ^ 2 ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv h_step_52576).comp_hasFDerivAt t hF
  have hP : HasFDerivAt (complexNormDef_20 Φ) _ t :=
    hinv.smul ((linearMapComplexEnnrealDef.hasFDerivAt.comp t h_step_43071).clm_apply h_step_43071)
  have hi := (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i).hasFDerivAt.comp t hP
  have h_step_18790 : HasDerivAt (fun w => Φ w i) (D i) t :=
    (lp.evalCLM ℂ (E := fun _ : ι => ℂ) (p := 2) i).hasFDerivAt.comp_hasDerivAt t hΦ
  have hq := (h_step_18790.hasFDerivAt.restrictScalars ℝ).norm_sq.mul hinv
  have h_step_55675 : (⇑(lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) ∘ complexNormDef_20 Φ) =
      fun w => ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := funext fun w => norm_eq_of_complex_lem_21 Φ w i
  rw [h_step_55675] at hi
  have key := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hi.unique hq)
  change (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) (fderiv ℝ (complexNormDef_20 Φ) t v) = _
  rw [hP.fderiv]
  refine key.trans ?_
  have aux_sym_7472 : inner ℝ (Φ t) (v • D) = (v * inner ℂ (Φ t) D).re := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← inner_smul_right]
    exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) _ _).symm
  set F := ‖Φ t‖ ^ 2 with h_step_29193
  simp
  rw [aux_sym_7472, ← h_step_29193]
  generalize inner ℂ (Φ t) D = μ
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  ring

private theorem complex_deriv_le_of_finset_lem_4 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) {L : ℝ}
    (hL : L * ‖Φ t‖ ^ 2 = 4 * ‖D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t‖ ^ 2)
    (A : Finset ι) :
    (∑ i ∈ A, ‖(⟨fderiv ℝ (complexNormDef_20 Φ) t 1 i, fderiv ℝ (complexNormDef_20 Φ) t I i⟩ : ℂ)‖) ^ 2 ≤ L := by
  have hF : 0 < ‖Φ t‖ := norm_pos_iff.2 h0
  have hgi : ∀ i, (D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t) i =
      D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i := fun i => rfl
  set g := D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t with hg
  have h_step_12338 : ∀ i, ‖(⟨fderiv ℝ (complexNormDef_20 Φ) t 1 i, fderiv ℝ (complexNormDef_20 Φ) t I i⟩ : ℂ)‖ =
      2 / ‖Φ t‖ ^ 2 * (‖Φ t i‖ * ‖g i‖) := by
    intro i
    rw [complex_deriv_eq_lem_67 Φ hΦ h0, complex_deriv_eq_lem_67 Φ hΦ h0, ← hgi]
    have hc : ‖starRingEnd ℂ (Φ t i) * g i‖ = ‖Φ t i‖ * ‖g i‖ := by
      rw [norm_mul, Complex.norm_conj]
    rw [← hc]
    generalize starRingEnd ℂ (Φ t i) * g i = c
    have hs : (0 : ℝ) ≤ 2 / ‖Φ t‖ ^ 2 := by positivity
    generalize 2 / ‖Φ t‖ ^ 2 = s at hs ⊢
    have aux_sym_9897 : (⟨s * (1 * c).re, s * (I * c).re⟩ : ℂ) = (s : ℂ) * starRingEnd ℂ c := by
      apply Complex.ext <;> simp
    rw [aux_sym_9897, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hs]
  have hsum : ∑ i ∈ A, ‖(⟨fderiv ℝ (complexNormDef_20 Φ) t 1 i, fderiv ℝ (complexNormDef_20 Φ) t I i⟩ : ℂ)‖ ≤
      2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖) := by
    rw [Finset.sum_congr rfl fun i _ => h_step_12338 i, ← Finset.mul_sum]
    gcongr
    exact norm_sum_le_of_complex_lem_23 _ _ A
  have hnn : 0 ≤ ∑ i ∈ A, ‖(⟨fderiv ℝ (complexNormDef_20 Φ) t 1 i, fderiv ℝ (complexNormDef_20 Φ) t I i⟩ : ℂ)‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  calc _ ≤ (2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖)) ^ 2 := pow_le_pow_left₀ hnn hsum 2
    _ = 4 * ‖g‖ ^ 2 / ‖Φ t‖ ^ 2 := by field_simp; ring
    _ = L := by rw [← hL]; field_simp

theorem aux_lem_27536 : auxDef_9457 := by
  intro h_step_36126 hLog ι O f hf hz
  obtain ⟨Φ, h_step_26462, hΦ⟩ := h_step_36126 ι O f hf
  have hO : IsOpen O := hf.1
  have aux_sym_8036 : ∀ t ∈ O, Φ t ≠ 0 := by
    intro t ht h
    obtain ⟨i, hi⟩ := hz t ht
    exact hi (by rw [← (hΦ t ht).1 i, h]; rfl)
  have hpos : ∀ t ∈ O, ‖Φ t‖ ^ 2 ≠ 0 := fun t ht => by
    have := norm_pos_iff.2 (aux_sym_8036 t ht)
    positivity
  have hsq : ∀ t ∈ O, complexNormSumDef_5 f t = ‖Φ t‖ ^ 2 := fun t ht => (hΦ t ht).2.symm
  have h_step_7858 : ContDiffOn ℝ 2 Φ O := (h_step_26462.contDiffOn hO).restrict_scalars ℝ
  have hFc : ContDiffOn ℝ 2 (fun w => ‖Φ w‖ ^ 2) O := (contDiff_norm_sq ℝ).comp_contDiffOn h_step_7858
  have aux_sym_5417 : ContDiffOn ℝ 2 (fun t => Real.log (complexNormSumDef_5 f t)) O :=
    (hFc.log hpos).congr fun t ht => by simp only [hsq t ht]
  refine ⟨aux_sym_5417, complexNormDef_20 Φ, ?_, fun t ht => ⟨fun i => ?_, ?_, fun A => ?_⟩⟩
  · exact (hFc.inv hpos).smul ((linearMapComplexEnnrealDef.contDiff.comp_contDiffOn h_step_7858).clm_apply h_step_7858)
  · rw [norm_eq_of_complex_lem_21, aux_sym_10912, hsq t ht, (hΦ t ht).1 i, div_eq_mul_inv]
  · have hs := lp.hasSum_norm (p := 2) (by norm_num) (Φ t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
    have hs' := hs.div_const (‖Φ t‖ ^ 2)
    rw [div_self (hpos t ht)] at hs'
    convert hs' using 1
    funext i
    rw [aux_sym_10912, hsq t ht, (hΦ t ht).1 i]
  · have aux_sym_398 : (fun w => Real.log (complexNormSumDef_5 f w)) =ᶠ[𝓝 t] fun w => Real.log (‖Φ w‖ ^ 2) :=
      Filter.eventually_of_mem (hO.mem_nhds ht) fun w hw => by simp only [hsq w hw]
    have h_step_51591 : aux_sym_2369 (fun w => Real.log (complexNormSumDef_5 f w)) t = aux_sym_2369 (fun w => Real.log (‖Φ w‖ ^ 2)) t := by
      simp only [aux_sym_2369, aux_sym_398.fderiv.fderiv_eq]
    rw [h_step_51591]
    exact complex_deriv_le_of_finset_lem_4 Φ
      (h_step_26462.differentiableAt (hO.mem_nhds ht)).hasDerivAt (aux_sym_8036 t ht)
      (hLog _ Φ t (h_step_26462.analyticAt (hO.mem_nhds ht)) (aux_sym_8036 t ht)).2 A

end aux_sym_5167.aux_sym_7962.Order
