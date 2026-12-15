import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 ConvexMeasureNs814)

variable {n : ℕ}

private def diffDef (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) (w : Space2 n) : Space2 n := fun i => h_step_hyp_11688 i + (ρ i : ℂ) * w i

private lemma diff_ne_zero_lem (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) : Differentiable ℂ (diffDef h_step_hyp_11688 ρ) := by
  unfold diffDef
  exact differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul (differentiable_apply i))

private def convexMeasureDef_752 (h_step_hyp_11688 : Space2 n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) : Space2 n ≃ᵐ Space2 n where
  toFun := diffDef h_step_hyp_11688 ρ
  invFun z i := (z i - h_step_hyp_11688 i) / ρ i
  left_inv w := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [diffDef]
    field_simp
    ring
  right_inv z := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [diffDef]
    field_simp
    ring
  measurable_toFun := (diff_ne_zero_lem h_step_hyp_11688 ρ).continuous.measurable
  measurable_invFun := by
    change Measurable fun (z : Space2 n) (i : Fin n) => (z i - h_step_hyp_11688 i) / (ρ i : ℂ)
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).sub_const _).div_const _

private lemma convex_measure_eq_lem_3714 (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure ℂ).map (fun z => a + (r : ℂ) * z) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
  have h : (fun z : ℂ => a + (r : ℂ) * z) = (a + ·) ∘ (r • ·) := by
    funext z
    simp [Complex.real_smul]
  rw [h, ← Measure.map_map (measurable_const_add a) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self,
    Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact (measurable_const_add a).aemeasurable

private lemma prod_ne_zero_lem_64 (c : ℝ) : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℂ)) := by
  rw [show ENNReal.ofReal c • (volume : Measure ℂ) = c.toNNReal • volume from (ENNReal.smul_def _ _).symm]
  infer_instance

private lemma prod_eq_lem_386 (h_step_hyp_11688 : Space2 n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) :
    (volume : Measure (Space2 n)).map (diffDef h_step_hyp_11688 ρ) = (∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹) • volume := by
  have hσ : ∀ i, SigmaFinite ((volume : Measure ℂ).map (fun z => h_step_hyp_11688 i + (ρ i : ℂ) * z)) := fun i => by
    rw [convex_measure_eq_lem_3714 _ (hρ i)]
    exact prod_ne_zero_lem_64 _
  have key := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure ℂ))
    (f := fun i z => h_step_hyp_11688 i + (ρ i : ℂ) * z) (fun i => by fun_prop)
  have hσ' : ∀ i, SigmaFinite (ENNReal.ofReal (ρ i ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i =>
    prod_ne_zero_lem_64 _
  simp only [convex_measure_eq_lem_3714 _ (hρ _)] at key
  change (Measure.pi fun _ : Fin n => (volume : Measure ℂ)).map (diffDef h_step_hyp_11688 ρ) = _
  rw [show diffDef h_step_hyp_11688 ρ = fun x i => h_step_hyp_11688 i + (ρ i : ℂ) * x i from rfl, key]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, volume_pi, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

private lemma prod_integral_eq_lem (h_step_hyp_11688 : Space2 n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : Space2 n → ℝ≥0∞) :
    ∫⁻ z in witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ, f z = (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∫⁻ w in ball 0 1, f (diffDef h_step_hyp_11688 ρ w) := by
  have h_le_hyp_10960 : ∀ i, ρ i ≠ 0 := fun i => (hρ i).ne'
  set e := convexMeasureDef_752 h_step_hyp_11688 h_le_hyp_10960
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos (hρ i) 2).ne', ENNReal.ofReal_one]
  have hvol : (volume : Measure (Space2 n)) = (∏ i, ENNReal.ofReal (ρ i ^ 2)) • volume.map e := by
    rw [show (e : Space2 n → Space2 n) = diffDef h_step_hyp_11688 ρ from rfl, prod_eq_lem_386 h_step_hyp_11688 h_le_hyp_10960, smul_smul, mvpoly_poly_tot_deg_le_lem_206,
      one_smul]
  have hpre : e ⁻¹' witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ = ball 0 1 := by
    ext w
    simp only [mem_preimage, witt_subspace_eq_of_mvpoly_poly_lem, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    change (∀ i, ‖h_step_hyp_11688 i + (ρ i : ℂ) * w i - h_step_hyp_11688 i‖ < ρ i) ↔ _
    refine forall_congr' fun i => ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_iff_lt_one_right (hρ i)
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, e.restrict_map, lintegral_map_equiv, hpre]
  rfl

private lemma convex_measure_le_lem_594 : 1 ≤ volume (ball (0 : Space2 n) 1) := by
  rw [ball_pi _ one_pos, volume_pi_pi]
  refine Finset.one_le_prod fun i _ => ?_
  rw [Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have : (1 : ℝ≥0) ≤ NNReal.pi := by
    rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]
    linarith [Real.pi_gt_three]
  exact_mod_cast this

private lemma mvpoly_poly_eq_lem_2310 (Δ : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space2 n => MvPolynomial.eval ζ Δ := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem mvpoly_poly_norm_ne_zero_lem : IsConvexMeasureEqPred174 := by
  intro artin_galois_prop_lem_1672 val_fld_2378 connected n h_step_hyp_11688 ρ Δ F hρ hΔ hF
  by_cases htop : ∫⁻ ζ in {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 = ⊤
  · rw [htop]
    exact le_top
  have h_le_hyp_10234 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  have hopen : IsOpen (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ) := by
    have : witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ = ⋂ i, (fun ζ : Space2 n => ‖ζ i - h_step_hyp_11688 i‖) ⁻¹' Iio (ρ i) := by
      ext ζ
      simp [witt_subspace_eq_of_mvpoly_poly_lem]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)
  have hcont : Continuous fun ζ : Space2 n => MvPolynomial.eval ζ Δ := (mvpoly_poly_eq_lem_2310 Δ).continuous
  have h_step_hyp_18560 : IsOpen {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ Δ ≠ 0} :=
    hopen.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨polynomial_rings_eq_lem_148, h_step_hyp_34084, -⟩ := connected n (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ) Δ hopen h_le_hyp_10234
  obtain ⟨g, hg, constantH⟩ := val_fld_2378 n (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ) (fun ζ => MvPolynomial.eval ζ Δ) F hopen
    (mvpoly_poly_eq_lem_2310 Δ).differentiableOn polynomial_rings_eq_lem_148 hF fun _ _ =>
      ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (lt_top_iff_ne_top.2 htop)⟩
  have h_norm_hyp_150 : h_step_hyp_11688 ∈ {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ Δ ≠ 0} := ⟨fun i => by simpa using hρ i, hΔ⟩
  have hint : ∫⁻ ζ in {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 =
      ∫⁻ ζ in witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ, ENNReal.ofReal (‖g ζ‖ ^ 2) := by
    rw [setLIntegral_congr_fun h_step_hyp_18560.measurableSet fun ζ hζ => by rw [← constantH hζ]]
    refine setLIntegral_congr (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (sep_subset _ _), measure_empty], measure_mono_null (fun ζ hζ => ?_) h_step_hyp_34084⟩) |>.trans
      (lintegral_congr fun ζ => ?_)
    · by_contra h
      exact hζ.2 ⟨hζ.1, h⟩
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint, prod_integral_eq_lem h_step_hyp_11688 hρ]
  set G := fun w => g (diffDef h_step_hyp_11688 ρ w)
  have hmaps : MapsTo (diffDef h_step_hyp_11688 ρ) (ball 0 1) (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ) := fun w hw i => by
    have hw' : ‖w i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm w i) (mem_ball_zero_iff.1 hw)
    change ‖h_step_hyp_11688 i + (ρ i : ℂ) * w i - h_step_hyp_11688 i‖ < ρ i
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_of_lt_one_right (hρ i) hw'
  have hG : DifferentiableOn ℂ G (ball 0 1) :=
    hg.comp (diff_ne_zero_lem h_step_hyp_11688 ρ).differentiableOn hmaps
  have h_eq_hyp_8354 := ((artin_galois_prop_lem_1672 n (ball 0 1) isOpen_ball).1 G hG).2 0 1 one_pos subset_rfl
  have h_ne_zero_hyp_1506 : G 0 = F h_step_hyp_11688 := by
    have : diffDef h_step_hyp_11688 ρ 0 = h_step_hyp_11688 := by
      funext i
      simp [diffDef]
    simp only [G, this]
    exact constantH h_norm_hyp_150
  rw [h_ne_zero_hyp_1506] at h_eq_hyp_8354
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
    mul_comm (∏ i, _)]
  gcongr
  calc ENNReal.ofReal (‖F h_step_hyp_11688‖ ^ 2) = ENNReal.ofReal (‖F h_step_hyp_11688‖ ^ 2) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (‖F h_step_hyp_11688‖ ^ 2) * volume (ball (0 : Space2 n) 1) := by gcongr; exact convex_measure_le_lem_594
    _ ≤ _ := h_eq_hyp_8354

end Arithmetic2.MilnorWood.MatrixLinearNs110
