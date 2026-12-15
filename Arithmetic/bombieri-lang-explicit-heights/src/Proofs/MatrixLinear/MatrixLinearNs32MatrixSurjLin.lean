import Proofs.MatrixLinear.HyperbolicMvpolyPolyMvpoly
import Proofs.ComplexAnalytic.ComplexAnalyticNs102MvpolyPolyCont

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic.MatrixLinearNs32

variable {N n : ℕ}

private lemma matrix_surj_prop_of_lin_indep_lem {k : ℕ} (g : Fin k → Space2 N)
    (hg : LinearIndependent ℂ g) : Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h := Matrix.rank_eq_finrank_span_row (Matrix.of g)
  unfold Matrix.rank at h
  rw [h, Module.finrank_fin_fun]
  exact (finrank_span_eq_card hg).trans (Fintype.card_fin k)

private lemma mvpoly_poly_cont_eq_lem_18 {k : ℕ} (P : Fin k → MvPolynomial (Fin N) ℂ) (y : Space2 N) :
    HasStrictFDerivAt (fun z : Space2 N => fun a => MvPolynomial.eval z (P a))
      (LinearMap.toContinuousLinearMap (Matrix.of fun a => deriv_sum_eq_lem_42 (P a) y).mulVecLin) y := by
  rw [hasStrictFDerivAt_pi']
  intro a
  obtain ⟨L, hL, h_step_hyp_62280⟩ := ComplexAnalyticNs102.mvpoly_poly_eq_lem_106 (P a) y
  convert hL using 1
  ext v
  simp [h_step_hyp_62280, Matrix.mulVec]

private lemma deriv_prop_lem_36 (C : Cone N n) (χ : Space2 n → Space2 N) (t₀ : Space2 n)
    (hfr : C.IsFrame (χ t₀) (derivDef_128 χ t₀)) (dt : Space2 n) : C.ConvexMeasureConeNs6 (χ t₀) (fderiv ℂ χ t₀ dt) := by
  intro j
  have hdt : dt = ∑ i, dt i • convexMeasureDef_898 i := by
    ext l
    simp [convexMeasureDef_898, Pi.single_apply]
  rw [hdt, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hfr.2.1 i.succ j
  simp only [derivDef_128, Fin.cons_succ] at this
  rw [map_smul, dotProduct_smul, this, smul_zero]

theorem matrix_linear_eq_lem_7608 (C : Cone N n) (χ : Space2 n → Space2 N) (t₀ : Space2 n) (hχ : AnalyticAt ℂ χ t₀)
    (hF : ∀ᶠ t in 𝓝 t₀, C.IsFrame (χ t) (derivDef_128 χ t)) :
    ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.matrix_linear_nonempty_lem_12] χ t₀, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t := by
  intro W hW
  have hfr : C.IsFrame (χ t₀) (derivDef_128 χ t₀) := hF.self_of_nhds
  have hy : χ t₀ ∈ C.matrix_linear_nonempty_lem_12 := hfr.1
  obtain ⟨μ, hμ, -⟩ := C.smooth (χ t₀) hy.1 hy.2
  let G : Matrix (Fin C.val_fld_3402) (Fin N) ℂ := Matrix.of fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) (χ t₀)
  let F : Space2 N → Space2 C.val_fld_3402 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  have h_diff_hyp_104 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (χ t₀) :=
    mvpoly_poly_cont_eq_lem_18 _ _
  obtain ⟨U, hU⟩ := G.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (matrix_surj_prop_of_lin_indep_lem _ hμ))
  have hGU : ∀ w, G.mulVec (U w) = w := fun w => LinearMap.congr_fun hU w
  have h_step_hyp_42352 : ∀ v, C.ConvexMeasureConeNs6 (χ t₀) v → G.mulVec v = 0 := fun v core_arithmetic_eq_lem_15176 => funext fun a => core_arithmetic_eq_lem_15176 (μ a)
  have polynomial_rings_le_lem_1006 : C.ConvexMeasureConeNs6 (χ t₀) (χ t₀) := by simpa [derivDef_128] using hfr.2.1 0
  have hdt : ∀ dt : Space2 n, fderiv ℂ χ t₀ dt = ∑ i, dt i • fderiv ℂ χ t₀ (convexMeasureDef_898 i) := by
    intro dt
    conv_lhs => rw [show dt = ∑ i, dt i • convexMeasureDef_898 i by ext l; simp [convexMeasureDef_898, Pi.single_apply]]
    simp [map_sum, map_smul]
  let E := ℂ × Space2 n × Space2 C.val_fld_3402
  let h_step_hyp_26106 : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (Space2 n × Space2 C.val_fld_3402)
  let h_step_hyp_58620 : E →L[ℂ] Space2 n :=
    (ContinuousLinearMap.fst ℂ (Space2 n) (Space2 C.val_fld_3402)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let h_step_hyp_14506 : E →L[ℂ] Space2 C.val_fld_3402 :=
    (ContinuousLinearMap.snd ℂ (Space2 n) (Space2 C.val_fld_3402)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let U' : Space2 C.val_fld_3402 →L[ℂ] Space2 N := LinearMap.toContinuousLinearMap U
  let Θ : E → Space2 N := fun p => p.1 • χ p.2.1 + U' p.2.2
  let p₀ : E := (1, t₀, 0)
  let witt_fld : E →L[ℂ] Space2 N := (fderiv ℂ χ t₀).comp h_step_hyp_58620 + h_step_hyp_26106.smulRight (χ t₀) + U'.comp h_step_hyp_14506
  have hΘ : HasStrictFDerivAt Θ witt_fld p₀ := by
    have h2 : HasStrictFDerivAt (fun p : E => χ p.2.1) ((fderiv ℂ χ t₀).comp h_step_hyp_58620) p₀ :=
      hχ.hasStrictFDerivAt.comp p₀ h_step_hyp_58620.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt Θ
        (h_step_hyp_26106 p₀ • (fderiv ℂ χ t₀).comp h_step_hyp_58620 + h_step_hyp_26106.smulRight (χ p₀.2.1) + U'.comp h_step_hyp_14506) p₀ :=
      (h_step_hyp_26106.hasStrictFDerivAt.fun_smul h2).add (U'.comp h_step_hyp_14506).hasStrictFDerivAt
    refine h3.congr_fderiv ?_
    rw [show h_step_hyp_26106 p₀ = 1 from rfl, one_smul]
  have h_step_hyp_35380 : ∀ supp_coeff_eq_lem_16 dt abs_lt_lem_58, witt_fld (supp_coeff_eq_lem_16, dt, abs_lt_lem_58) = fderiv ℂ χ t₀ dt + supp_coeff_eq_lem_16 • χ t₀ + U abs_lt_lem_58 := by
    intro supp_coeff_eq_lem_16 dt abs_lt_lem_58
    simp only [witt_fld, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have h_step_hyp_11670 : ∀ supp_coeff_eq_lem_16 dt abs_lt_lem_58, G.mulVec (witt_fld (supp_coeff_eq_lem_16, dt, abs_lt_lem_58)) = abs_lt_lem_58 := by
    intro supp_coeff_eq_lem_16 dt abs_lt_lem_58
    rw [h_step_hyp_35380, Matrix.mulVec_add, Matrix.mulVec_add, h_step_hyp_42352 _ (deriv_prop_lem_36 C χ t₀ hfr dt),
      Matrix.mulVec_smul, h_step_hyp_42352 _ polynomial_rings_le_lem_1006, hGU]
    simp
  have hinj : Function.Injective witt_fld := by
    refine (injective_iff_map_eq_zero witt_fld).2 ?_
    rintro ⟨supp_coeff_eq_lem_16, dt, abs_lt_lem_58⟩ h
    have hw : abs_lt_lem_58 = 0 := by rw [← h_step_hyp_11670 supp_coeff_eq_lem_16 dt abs_lt_lem_58, h, Matrix.mulVec_zero]
    subst hw
    rw [h_step_hyp_35380, map_zero, add_zero, hdt] at h
    have hsum : ∑ i, (Fin.cons supp_coeff_eq_lem_16 dt : Fin (n + 1) → ℂ) i • derivDef_128 χ t₀ i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [derivDef_128, add_comm] using h
    have hz := Fintype.linearIndependent_iff.1 hfr.2.2 _ hsum
    have hc : supp_coeff_eq_lem_16 = 0 := by simpa using hz 0
    have ht : dt = 0 := funext fun i => by simpa using hz i.succ
    subst hc
    subst ht
    rfl
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (Space2 N) := by
    have := C.dim
    simp only [E, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  let e : E ≃L[ℂ] Space2 N :=
    (LinearMap.linearEquivOfInjective (witt_fld : E →ₗ[ℂ] Space2 N) hinj hdim).toContinuousLinearEquiv
  have h_step_hyp_17510 : HasStrictFDerivAt Θ (e : E →L[ℂ] Space2 N) p₀ := hΘ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have h_step_hyp_59398 : Θ p₀ = χ t₀ := by simp [Θ, p₀]
  have mvpoly_poly_coeff_eq_lem_106 : map Θ (𝓝 p₀) = 𝓝 (χ t₀) := h_step_hyp_59398 ▸ h_step_hyp_17510.map_nhds_eq_of_equiv
  let Λ : E → E := fun p => (p.1, p.2.1, F (Θ p))
  have hΛ : HasStrictFDerivAt Λ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) p₀ := by
    have h_step_hyp_41260 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (Θ p₀) := by
      rw [h_step_hyp_59398]; exact h_diff_hyp_104
    have h := h_step_hyp_26106.hasStrictFDerivAt.prodMk (h_step_hyp_58620.hasStrictFDerivAt.prodMk (h_step_hyp_41260.comp p₀ hΘ))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨supp_coeff_eq_lem_16, dt, abs_lt_lem_58⟩ => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, h_step_hyp_11670]
    rfl
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hsrc : P.source ∈ 𝓝 p₀ := P.open_source.mem_nhds hΛ.mem_toOpenPartialHomeomorph_source
  have htend : Tendsto (fun p : E => p.2.1) (𝓝 p₀) (𝓝 t₀) := h_step_hyp_58620.continuous.tendsto p₀
  have h_step_hyp_58940 : ∀ᶠ p in 𝓝 p₀, p ∈ P.source ∧ p.2.1 ∈ W ∧ χ p.2.1 ∈ C.matrix_linear_nonempty_lem_12 :=
    (Filter.eventually_of_mem hsrc fun _ h => h).and
      (htend.eventually ((Filter.eventually_of_mem hW fun _ h => h).and (hF.mono fun _ h => h.1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h_step_hyp_58940
  have h_step_hyp_6472 : Θ '' ball p₀ ε ∈ 𝓝 (χ t₀) := mvpoly_poly_coeff_eq_lem_106 ▸ image_mem_map (ball_mem_nhds p₀ hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h_step_hyp_6472] with z hz hzC
  obtain ⟨⟨c, t, w⟩, hp, rfl⟩ := hz
  have hp' : ((c, t, 0) : E) ∈ ball p₀ ε := by
    rw [mem_ball] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    simp only [Prod.dist_eq, dist_self, p₀]
    exact max_le_max le_rfl (max_le_max le_rfl dist_nonneg)
  obtain ⟨hs, h_step_hyp_30354, h_step_hyp_48720⟩ := hball hp
  obtain ⟨hs', -, -⟩ := hball hp'
  have h_step_hyp_29832 : Λ (c, t, w) = Λ (c, t, 0) := by
    have h1 : F (Θ (c, t, w)) = 0 := funext fun a => hzC.2 (μ a)
    have h2 : F (Θ (c, t, 0)) = 0 := by
      funext a
      obtain ⟨d, hd⟩ := C.homogeneous (μ a)
      simp only [F, Θ, map_zero, add_zero]
      rw [ComplexAnalyticNs102.matrix_linear_eq_lem_136 hd, h_step_hyp_48720.2 (μ a), mul_zero]
      rfl
    simp only [Λ, h1, h2]
  have heq := P.injOn hs hs' h_step_hyp_29832
  have hw : w = 0 := congrArg (fun p : E => p.2.2) heq
  subst hw
  exact ⟨t, h_step_hyp_30354, c, by simp [Θ]⟩

end Arithmetic2.Hyperbolic.MatrixLinearNs32
