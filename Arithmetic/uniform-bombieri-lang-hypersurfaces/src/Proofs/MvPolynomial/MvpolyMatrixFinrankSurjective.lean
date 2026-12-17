import Proofs.Measure.MeasureIntegrableIntegral18
import Proofs.Derivation.DerivationMvpolyMatrix9

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs116

variable {N n : ℕ}

private lemma matrix_surjective_of_lin_indep_complex_lem {k : ℕ} (g : Fin k → AuxStruct22 N)
    (hg : LinearIndependent ℂ g) : Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h := Matrix.rank_eq_finrank_span_row (Matrix.of g)
  unfold Matrix.rank at h
  rw [h, Module.finrank_fin_fun]
  exact (finrank_span_eq_card hg).trans (Fintype.card_fin k)

private lemma mvpoly_matrix_of_complex_lem_4 {k : ℕ} (P : Fin k → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    HasStrictFDerivAt (fun z : AuxStruct22 N => fun a => MvPolynomial.eval z (P a))
      (LinearMap.toContinuousLinearMap (Matrix.of fun a => aux_sym_5438 (P a) y).mulVecLin) y := by
  rw [hasStrictFDerivAt_pi']
  intro a
  obtain ⟨L, hL, h_step_55136⟩ := DerivationMvpolyNs21.mvpoly_complex_lem_5 (P a) y
  convert hL using 1
  ext v
  simp [h_step_55136, Matrix.mulVec]

private lemma complex_deriv_lem_139 (C : Cone N n) (χ : AuxStruct22 n → AuxStruct22 N) (t₀ : AuxStruct22 n)
    (hfr : C.AuxNs564 (χ t₀) (complexDerivDef_41 χ t₀)) (dt : AuxStruct22 n) : C.AuxNs410 (χ t₀) (fderiv ℂ χ t₀ dt) := by
  intro j
  have hdt : dt = ∑ i, dt i • aux_decl_1015 i := by
    ext l
    simp [aux_decl_1015, Pi.single_apply]
  rw [hdt, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hfr.2.1 i.succ j
  simp only [complexDerivDef_41, Fin.cons_succ] at this
  rw [map_smul, dotProduct_smul, this, smul_zero]

theorem complex_eventually_eq_of_analytic_lem (C : Cone N n) (χ : AuxStruct22 n → AuxStruct22 N) (t₀ : AuxStruct22 n) (hχ : AnalyticAt ℂ χ t₀)
    (hF : ∀ᶠ t in 𝓝 t₀, C.AuxNs564 (χ t) (complexDerivDef_41 χ t)) :
    ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.aux_sym_8060] χ t₀, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t := by
  intro W hW
  have hfr : C.AuxNs564 (χ t₀) (complexDerivDef_41 χ t₀) := hF.self_of_nhds
  have hy : χ t₀ ∈ C.aux_sym_8060 := hfr.1
  obtain ⟨μ, hμ, -⟩ := C.smooth (χ t₀) hy.1 hy.2
  let G : Matrix (Fin C.fld_1519) (Fin N) ℂ := Matrix.of fun a => aux_sym_5438 (C.eqn (μ a)) (χ t₀)
  let F : AuxStruct22 N → AuxStruct22 C.fld_1519 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  have h_step_55963 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (χ t₀) :=
    mvpoly_matrix_of_complex_lem_4 _ _
  obtain ⟨U, hU⟩ := G.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (matrix_surjective_of_lin_indep_complex_lem _ hμ))
  have hGU : ∀ w, G.mulVec (U w) = w := fun w => LinearMap.congr_fun hU w
  have h_step_37369 : ∀ v, C.AuxNs410 (χ t₀) v → G.mulVec v = 0 := fun v aux_sym_6589 => funext fun a => aux_sym_6589 (μ a)
  have aux_sym_5826 : C.AuxNs410 (χ t₀) (χ t₀) := by simpa [complexDerivDef_41] using hfr.2.1 0
  have hdt : ∀ dt : AuxStruct22 n, fderiv ℂ χ t₀ dt = ∑ i, dt i • fderiv ℂ χ t₀ (aux_decl_1015 i) := by
    intro dt
    conv_lhs => rw [show dt = ∑ i, dt i • aux_decl_1015 i by ext l; simp [aux_decl_1015, Pi.single_apply]]
    simp [map_sum, map_smul]
  let E := ℂ × AuxStruct22 n × AuxStruct22 C.fld_1519
  let h_step_23078 : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (AuxStruct22 n × AuxStruct22 C.fld_1519)
  let h_step_51895 : E →L[ℂ] AuxStruct22 n :=
    (ContinuousLinearMap.fst ℂ (AuxStruct22 n) (AuxStruct22 C.fld_1519)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let h_step_12794 : E →L[ℂ] AuxStruct22 C.fld_1519 :=
    (ContinuousLinearMap.snd ℂ (AuxStruct22 n) (AuxStruct22 C.fld_1519)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let U' : AuxStruct22 C.fld_1519 →L[ℂ] AuxStruct22 N := LinearMap.toContinuousLinearMap U
  let Θ : E → AuxStruct22 N := fun p => p.1 • χ p.2.1 + U' p.2.2
  let p₀ : E := (1, t₀, 0)
  let aux_sym_2771 : E →L[ℂ] AuxStruct22 N := (fderiv ℂ χ t₀).comp h_step_51895 + h_step_23078.smulRight (χ t₀) + U'.comp h_step_12794
  have hΘ : HasStrictFDerivAt Θ aux_sym_2771 p₀ := by
    have h2 : HasStrictFDerivAt (fun p : E => χ p.2.1) ((fderiv ℂ χ t₀).comp h_step_51895) p₀ :=
      hχ.hasStrictFDerivAt.comp p₀ h_step_51895.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt Θ
        (h_step_23078 p₀ • (fderiv ℂ χ t₀).comp h_step_51895 + h_step_23078.smulRight (χ p₀.2.1) + U'.comp h_step_12794) p₀ :=
      (h_step_23078.hasStrictFDerivAt.fun_smul h2).add (U'.comp h_step_12794).hasStrictFDerivAt
    refine h3.congr_fderiv ?_
    rw [show h_step_23078 p₀ = 1 from rfl, one_smul]
  have h_step_31190 : ∀ aux_sym_7769 dt aux_sym_1254, aux_sym_2771 (aux_sym_7769, dt, aux_sym_1254) = fderiv ℂ χ t₀ dt + aux_sym_7769 • χ t₀ + U aux_sym_1254 := by
    intro aux_sym_7769 dt aux_sym_1254
    simp only [aux_sym_2771, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have h_step_10268 : ∀ aux_sym_7769 dt aux_sym_1254, G.mulVec (aux_sym_2771 (aux_sym_7769, dt, aux_sym_1254)) = aux_sym_1254 := by
    intro aux_sym_7769 dt aux_sym_1254
    rw [h_step_31190, Matrix.mulVec_add, Matrix.mulVec_add, h_step_37369 _ (complex_deriv_lem_139 C χ t₀ hfr dt),
      Matrix.mulVec_smul, h_step_37369 _ aux_sym_5826, hGU]
    simp
  have hinj : Function.Injective aux_sym_2771 := by
    refine (injective_iff_map_eq_zero aux_sym_2771).2 ?_
    rintro ⟨aux_sym_7769, dt, aux_sym_1254⟩ h
    have hw : aux_sym_1254 = 0 := by rw [← h_step_10268 aux_sym_7769 dt aux_sym_1254, h, Matrix.mulVec_zero]
    subst hw
    rw [h_step_31190, map_zero, add_zero, hdt] at h
    have hsum : ∑ i, (Fin.cons aux_sym_7769 dt : Fin (n + 1) → ℂ) i • complexDerivDef_41 χ t₀ i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [complexDerivDef_41, add_comm] using h
    have hz := Fintype.linearIndependent_iff.1 hfr.2.2 _ hsum
    have hc : aux_sym_7769 = 0 := by simpa using hz 0
    have ht : dt = 0 := funext fun i => by simpa using hz i.succ
    subst hc
    subst ht
    rfl
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (AuxStruct22 N) := by
    have := C.dim
    simp only [E, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  let e : E ≃L[ℂ] AuxStruct22 N :=
    (LinearMap.linearEquivOfInjective (aux_sym_2771 : E →ₗ[ℂ] AuxStruct22 N) hinj hdim).toContinuousLinearEquiv
  have h_step_15447 : HasStrictFDerivAt Θ (e : E →L[ℂ] AuxStruct22 N) p₀ := hΘ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have h_step_52553 : Θ p₀ = χ t₀ := by simp [Θ, p₀]
  have aux_sym_5060 : map Θ (𝓝 p₀) = 𝓝 (χ t₀) := h_step_52553 ▸ h_step_15447.map_nhds_eq_of_equiv
  let Λ : E → E := fun p => (p.1, p.2.1, F (Θ p))
  have hΛ : HasStrictFDerivAt Λ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) p₀ := by
    have h_step_36427 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (Θ p₀) := by
      rw [h_step_52553]; exact h_step_55963
    have h := h_step_23078.hasStrictFDerivAt.prodMk (h_step_51895.hasStrictFDerivAt.prodMk (h_step_36427.comp p₀ hΘ))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨aux_sym_7769, dt, aux_sym_1254⟩ => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, h_step_10268]
    rfl
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hsrc : P.source ∈ 𝓝 p₀ := P.open_source.mem_nhds hΛ.mem_toOpenPartialHomeomorph_source
  have htend : Tendsto (fun p : E => p.2.1) (𝓝 p₀) (𝓝 t₀) := h_step_51895.continuous.tendsto p₀
  have h_step_52168 : ∀ᶠ p in 𝓝 p₀, p ∈ P.source ∧ p.2.1 ∈ W ∧ χ p.2.1 ∈ C.aux_sym_8060 :=
    (Filter.eventually_of_mem hsrc fun _ h => h).and
      (htend.eventually ((Filter.eventually_of_mem hW fun _ h => h).and (hF.mono fun _ h => h.1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h_step_52168
  have h_step_5657 : Θ '' ball p₀ ε ∈ 𝓝 (χ t₀) := aux_sym_5060 ▸ image_mem_map (ball_mem_nhds p₀ hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h_step_5657] with z hz hzC
  obtain ⟨⟨c, t, w⟩, hp, rfl⟩ := hz
  have hp' : ((c, t, 0) : E) ∈ ball p₀ ε := by
    rw [mem_ball] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    simp only [Prod.dist_eq, dist_self, p₀]
    exact max_le_max le_rfl (max_le_max le_rfl dist_nonneg)
  obtain ⟨hs, h_step_26790, h_step_43123⟩ := hball hp
  obtain ⟨hs', -, -⟩ := hball hp'
  have h_step_26355 : Λ (c, t, w) = Λ (c, t, 0) := by
    have h1 : F (Θ (c, t, w)) = 0 := funext fun a => hzC.2 (μ a)
    have h2 : F (Θ (c, t, 0)) = 0 := by
      funext a
      obtain ⟨d, hd⟩ := C.homogeneous (μ a)
      simp only [F, Θ, map_zero, add_zero]
      rw [DerivationMvpolyNs21.eval_lem hd, h_step_43123.2 (μ a), mul_zero]
      rfl
    simp only [Λ, h1, h2]
  have heq := P.injOn hs hs' h_step_26355
  have hw : w = 0 := congrArg (fun p : E => p.2.2) heq
  subst hw
  exact ⟨t, h_step_26790, c, by simp [Θ]⟩

end aux_sym_5167.AuxNs5459.AuxNs116
