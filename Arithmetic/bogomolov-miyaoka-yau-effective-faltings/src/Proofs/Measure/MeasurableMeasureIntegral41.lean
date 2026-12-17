import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 AuxNs2591)

variable {n : ℕ}

private def complexDef_336 (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) (w : AuxStruct22 n) : AuxStruct22 n := fun i => h_step_10285 i + (ρ i : ℂ) * w i

private lemma complex_deriv_lem_21 (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) : Differentiable ℂ (complexDef_336 h_step_10285 ρ) := by
  unfold complexDef_336
  exact differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul (differentiable_apply i))

private def measurableComplexDef_2 (h_step_10285 : AuxStruct22 n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) : AuxStruct22 n ≃ᵐ AuxStruct22 n where
  toFun := complexDef_336 h_step_10285 ρ
  invFun z i := (z i - h_step_10285 i) / ρ i
  left_inv w := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [complexDef_336]
    field_simp
    ring
  right_inv z := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [complexDef_336]
    field_simp
    ring
  measurable_toFun := (complex_deriv_lem_21 h_step_10285 ρ).continuous.measurable
  measurable_invFun := by
    change Measurable fun (z : AuxStruct22 n) (i : Fin n) => (z i - h_step_10285 i) / (ρ i : ℂ)
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).sub_const _).div_const _

private lemma measure_complex_eq_lem_2 (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure ℂ).map (fun z => a + (r : ℂ) * z) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
  have h : (fun z : ℂ => a + (r : ℂ) * z) = (a + ·) ∘ (r • ·) := by
    funext z
    simp [Complex.real_smul]
  rw [h, ← Measure.map_map (measurable_const_add a) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self,
    Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact (measurable_const_add a).aemeasurable

private lemma measure_complex_lem_6 (c : ℝ) : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℂ)) := by
  rw [show ENNReal.ofReal c • (volume : Measure ℂ) = c.toNNReal • volume from (ENNReal.smul_def _ _).symm]
  infer_instance

private lemma measure_ennreal_eq_lem_3 (h_step_10285 : AuxStruct22 n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) :
    (volume : Measure (AuxStruct22 n)).map (complexDef_336 h_step_10285 ρ) = (∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹) • volume := by
  have hσ : ∀ i, SigmaFinite ((volume : Measure ℂ).map (fun z => h_step_10285 i + (ρ i : ℂ) * z)) := fun i => by
    rw [measure_complex_eq_lem_2 _ (hρ i)]
    exact measure_complex_lem_6 _
  have key := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure ℂ))
    (f := fun i z => h_step_10285 i + (ρ i : ℂ) * z) (fun i => by fun_prop)
  have hσ' : ∀ i, SigmaFinite (ENNReal.ofReal (ρ i ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i =>
    measure_complex_lem_6 _
  simp only [measure_complex_eq_lem_2 _ (hρ _)] at key
  change (Measure.pi fun _ : Fin n => (volume : Measure ℂ)).map (complexDef_336 h_step_10285 ρ) = _
  rw [show complexDef_336 h_step_10285 ρ = fun x i => h_step_10285 i + (ρ i : ℂ) * x i from rfl, key]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, volume_pi, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

private lemma integral_dist_eq_of_nnreal_lem_2 (h_step_10285 : AuxStruct22 n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : AuxStruct22 n → ℝ≥0∞) :
    ∫⁻ z in aux_decl_80 h_step_10285 ρ, f z = (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∫⁻ w in ball 0 1, f (complexDef_336 h_step_10285 ρ w) := by
  have h_step_39170 : ∀ i, ρ i ≠ 0 := fun i => (hρ i).ne'
  set e := measurableComplexDef_2 h_step_10285 h_step_39170
  have aux_sym_8200 : (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos (hρ i) 2).ne', ENNReal.ofReal_one]
  have hvol : (volume : Measure (AuxStruct22 n)) = (∏ i, ENNReal.ofReal (ρ i ^ 2)) • volume.map e := by
    rw [show (e : AuxStruct22 n → AuxStruct22 n) = complexDef_336 h_step_10285 ρ from rfl, measure_ennreal_eq_lem_3 h_step_10285 h_step_39170, smul_smul, aux_sym_8200,
      one_smul]
  have hpre : e ⁻¹' aux_decl_80 h_step_10285 ρ = ball 0 1 := by
    ext w
    simp only [mem_preimage, aux_decl_80, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    change (∀ i, ‖h_step_10285 i + (ρ i : ℂ) * w i - h_step_10285 i‖ < ρ i) ↔ _
    refine forall_congr' fun i => ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_iff_lt_one_right (hρ i)
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, e.restrict_map, lintegral_map_equiv, hpre]
  rfl

private lemma measure_dist_le_lem : 1 ≤ volume (ball (0 : AuxStruct22 n) 1) := by
  rw [ball_pi _ one_pos, volume_pi_pi]
  refine Finset.one_le_prod fun i _ => ?_
  rw [Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have : (1 : ℝ≥0) ≤ NNReal.pi := by
    rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]
    linarith [Real.pi_gt_three]
  exact_mod_cast this

private lemma mvpoly_complex_lem_33 (Δ : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : AuxStruct22 n => MvPolynomial.eval ζ Δ := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem aux_lem_24427 : auxDef_9643 := by
  intro aux_sym_5811 aux_sym_4003 connected n h_step_10285 ρ Δ F hρ hΔ hF
  by_cases htop : ∫⁻ ζ in {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 = ⊤
  · rw [htop]
    exact le_top
  have h_step_36501 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  have hopen : IsOpen (aux_decl_80 h_step_10285 ρ) := by
    have : aux_decl_80 h_step_10285 ρ = ⋂ i, (fun ζ : AuxStruct22 n => ‖ζ i - h_step_10285 i‖) ⁻¹' Iio (ρ i) := by
      ext ζ
      simp [aux_decl_80]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)
  have hcont : Continuous fun ζ : AuxStruct22 n => MvPolynomial.eval ζ Δ := (mvpoly_complex_lem_33 Δ).continuous
  have h_step_16402 : IsOpen {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ Δ ≠ 0} :=
    hopen.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨aux_sym_446, h_step_30039, -⟩ := connected n (aux_decl_80 h_step_10285 ρ) Δ hopen h_step_36501
  obtain ⟨g, hg, aux_sym_3576⟩ := aux_sym_4003 n (aux_decl_80 h_step_10285 ρ) (fun ζ => MvPolynomial.eval ζ Δ) F hopen
    (mvpoly_complex_lem_33 Δ).differentiableOn aux_sym_446 hF fun _ _ =>
      ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (lt_top_iff_ne_top.2 htop)⟩
  have h_step_48321 : h_step_10285 ∈ {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ Δ ≠ 0} := ⟨fun i => by simpa using hρ i, hΔ⟩
  have hint : ∫⁻ ζ in {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 =
      ∫⁻ ζ in aux_decl_80 h_step_10285 ρ, ENNReal.ofReal (‖g ζ‖ ^ 2) := by
    rw [setLIntegral_congr_fun h_step_16402.measurableSet fun ζ hζ => by rw [← aux_sym_3576 hζ]]
    refine setLIntegral_congr (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (sep_subset _ _), measure_empty], measure_mono_null (fun ζ hζ => ?_) h_step_30039⟩) |>.trans
      (lintegral_congr fun ζ => ?_)
    · by_contra h
      exact hζ.2 ⟨hζ.1, h⟩
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint, integral_dist_eq_of_nnreal_lem_2 h_step_10285 hρ]
  set G := fun w => g (complexDef_336 h_step_10285 ρ w)
  have hmaps : MapsTo (complexDef_336 h_step_10285 ρ) (ball 0 1) (aux_decl_80 h_step_10285 ρ) := fun w hw i => by
    have hw' : ‖w i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm w i) (mem_ball_zero_iff.1 hw)
    change ‖h_step_10285 i + (ρ i : ℂ) * w i - h_step_10285 i‖ < ρ i
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_of_lt_one_right (hρ i) hw'
  have hG : DifferentiableOn ℂ G (ball 0 1) :=
    hg.comp (complex_deriv_lem_21 h_step_10285 ρ).differentiableOn hmaps
  have h_step_47938 := ((aux_sym_5811 n (ball 0 1) isOpen_ball).1 G hG).2 0 1 one_pos subset_rfl
  have h_step_41509 : G 0 = F h_step_10285 := by
    have : complexDef_336 h_step_10285 ρ 0 = h_step_10285 := by
      funext i
      simp [complexDef_336]
    simp only [G, this]
    exact aux_sym_3576 h_step_48321
  rw [h_step_41509] at h_step_47938
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
    mul_comm (∏ i, _)]
  gcongr
  calc ENNReal.ofReal (‖F h_step_10285‖ ^ 2) = ENNReal.ofReal (‖F h_step_10285‖ ^ 2) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (‖F h_step_10285‖ ^ 2) * volume (ball (0 : AuxStruct22 n) 1) := by gcongr; exact measure_dist_le_lem
    _ ≤ _ := h_step_47938

end aux_sym_5167.aux_sym_7962.aux_sym_279
