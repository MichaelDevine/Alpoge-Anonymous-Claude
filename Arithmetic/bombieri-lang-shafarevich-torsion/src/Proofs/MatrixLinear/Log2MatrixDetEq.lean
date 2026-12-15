import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

private theorem matrix_det_eq_of_diff_lem_4 {m : ℕ} (M : Space2 N →ₗ[ℂ] Space2 m) :
    Differentiable ℂ fun B : Fin m → Space2 N => (Matrix.of fun a b => M (B b) a).det := by
  have hM : ∀ a b, Differentiable ℂ fun B : Fin m → Space2 N => M (B b) a := fun a b =>
    (differentiable_apply a).comp ((LinearMap.toContinuousLinearMap M).differentiable.comp (differentiable_apply b))
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
      Differentiable ℂ fun B : Fin m → Space2 N => ∏ i ∈ s, M (B i) (σ i) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hM _ _).mul ih
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact Differentiable.fun_sum fun σ _ => (mvpoly_poly_tot_deg_le_lem_206 σ Finset.univ).const_smul _

private theorem lin_indep_matrix_iff_of_submodule_lem {m : ℕ} (M : Space2 N →ₗ[ℂ] Space2 m)
    {J B : Fin m → Space2 N} (matrix_eq_zero_lem_168 : (Matrix.of fun a b => M (J b) a).det ≠ 0)
    (hB : ∀ b, B b ∈ Submodule.span ℂ (Set.range J)) :
    LinearIndependent ℂ B ↔ (Matrix.of fun a b => M (B b) a).det ≠ 0 := by
  have key : ∀ A : Fin m → Space2 N,
      LinearIndependent ℂ (fun b => M (A b)) ↔ (Matrix.of fun a b => M (A b) a).det ≠ 0 := by
    intro A
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    rfl
  have h_lin_indep_hyp_66 := (key J).2 matrix_eq_zero_lem_168
  rw [← key]
  refine ⟨fun hBi => hBi.map ?_, fun h => h.of_comp M⟩
  rw [Submodule.disjoint_def]
  intro v core_arithmetic_eq_lem_15176 h_step_hyp_61964
  have h_step_hyp_5540 : v ∈ Submodule.span ℂ (Set.range J) := Submodule.span_le.2 (Set.range_subset_iff.2 hB) core_arithmetic_eq_lem_15176
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_step_hyp_5540
  have hsum : ∑ i, w i • M (J i) = 0 := by simpa [map_sum, map_smul] using h_step_hyp_61964
  have hw := Fintype.linearIndependent_iff.1 h_lin_indep_hyp_66 w hsum
  simp [hw]

private theorem diff_iff_lem_2 (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (h_step_hyp_16184 : IsSumIffPred8) (C : Pair N n)
    {y₀ : Space2 N} (hy₀ : y₀ ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ G : Space2 N → ℂ, Differentiable ℂ G ∧ ∀ᶠ y in 𝓝[C.matrix_linear_nonempty_lem_12] y₀, (y ∈ C.tot_deg_ne_zero_lem_2 ↔ G y ≠ 0) := by
  obtain ⟨-, -, hcone⟩ := h_step_hyp_47220 N n C.toCone
  obtain ⟨-, ⟨V, hV⟩, -, h_step_hyp_260, hcover⟩ := hcone y₀ hy₀
  obtain ⟨χ, hχ, h_lt_hyp_1466, matrix_eq_zero_lem_168⟩ := h_step_hyp_260 V hV
  have h_le_hyp_8654 : χ 0 = y₀ := by simpa [derivDef_128] using congrFun h_lt_hyp_1466 0
  obtain ⟨⟨c₀, hc₀⟩, -⟩ := h_step_hyp_16184 N n C y₀ hy₀
  have h_lin_indep_hyp_66 : LinearIndependent ℂ (derivDef_128 χ 0) := h_lt_hyp_1466 ▸ hV.2.2
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ (derivDef_128 χ 0))
    (LinearMap.ker_eq_bot'.2 fun w hw => funext (Fintype.linearIndependent_iff.1 h_lin_indep_hyp_66 w
      (by simpa [Fintype.linearCombination_apply] using hw)))
  set Φ : (Fin (n + 1) → Space2 N) → ℂ := fun B => (Matrix.of fun a b => M (B b) a).det with hΦ
  have h_step_hyp_29972 : Differentiable ℂ Φ := matrix_det_eq_of_diff_lem_4 M
  have h_step_hyp_7622 : Φ (derivDef_128 χ 0) ≠ 0 := by
    have h1 : (Matrix.of fun a b => M (derivDef_128 χ 0 b) a) = 1 := by
      ext a b
      have h := LinearMap.congr_fun hM (Pi.single b 1)
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at h
      simp [h, Matrix.one_apply, Pi.single_apply]
    simp [hΦ, h1]
  have h_mem_hyp_1720 : ContinuousAt (derivDef_128 χ) 0 := by
    refine continuousAt_pi.2 (Fin.cases ?_ fun j => ?_)
    · simpa [derivDef_128] using hχ.continuousAt
    · simp only [derivDef_128, Fin.cons_succ]
      exact hχ.fderiv.continuousAt.clm_apply continuousAt_const
  have hW : ∀ᶠ t in 𝓝 (0 : Space2 n), Φ (derivDef_128 χ t) ≠ 0 ∧ C.IsFrame (χ t) (derivDef_128 χ t) :=
    ((h_step_hyp_29972.continuous.continuousAt.comp h_mem_hyp_1720).eventually_ne h_step_hyp_7622).and matrix_eq_zero_lem_168
  have h_step_hyp_47996 := hcover χ 0 hχ h_le_hyp_8654 matrix_eq_zero_lem_168 _ hW
  set F : Space2 N → Fin (n + 1) → Space2 N := fun y => Fin.cons y fun j => schemes_curves_prop_lem_8 C.field y (c₀ j) with hF
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : MvPolynomial (Fin N) ℂ, Differentiable ℂ fun y : Space2 N => MvPolynomial.eval y p :=
    fun p => differentiableOn_univ.1 (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn
  have h_diff_hyp_104 : Differentiable ℂ F := by
    refine differentiable_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp [hF]
    · simp only [hF, Fin.cons_succ]
      exact differentiable_pi.2 fun l =>
        Differentiable.fun_sum fun i _ => (differentiable_const _).mul (matrix_linear_eq_of_mvpoly_poly_lem_444 _)
  have h_step_hyp_30842 : ∀ᶠ y in 𝓝 y₀, LinearIndependent ℂ (C.mvpolyPolyCoeffDef y c₀) := by
    have hcont : Continuous fun y => C.mvpolyPolyCoeffDef y c₀ := by
      refine continuous_pi (Fin.cases ?_ fun j => ?_)
      · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_zero]
        exact continuous_pi fun a => MvPolynomial.continuous_eval _
      · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ]
        exact continuous_pi fun l =>
          continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)
    exact hcont.continuousAt.eventually hc₀.2.eventually
  refine ⟨fun y => Φ (F y), h_step_hyp_29972.comp h_diff_hyp_104, ?_⟩
  filter_upwards [h_step_hyp_47996, nhdsWithin_le_nhds h_step_hyp_30842, self_mem_nhdsWithin] with y ⟨t, ⟨h_step_hyp_24056, h_has_deriv_hyp_4⟩, c, hyc⟩ hli hy
  have h_step_hyp_26934 := C.fibre y hy
  have htan : ∀ b, C.ConvexMeasureConeNs6 y (F y b) := by
    refine Fin.cases ?_ fun j => ?_
    · obtain ⟨c', hc', -⟩ := h_step_hyp_26934.2.2.2.1
      have h := h_step_hyp_26934.1 c'
      rw [hc'] at h
      exact h
    · exact h_step_hyp_26934.1 (c₀ j)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (by simp [hyc])
  have h_mem_hyp_2074 : ∀ b, F y b ∈ Submodule.span ℂ (Set.range (derivDef_128 χ t)) := fun b => by
    have h1 : C.ConvexMeasureConeNs6 (χ t) (F y b) := by
      have h := ((hcone y hy).1 c⁻¹ (inv_ne_zero hc)).2 _ (htan b)
      have h' : c⁻¹ • y = χ t := by rw [hyc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rwa [h'] at h
    exact (hcone (χ t) h_has_deriv_hyp_4.1).2.2.1 _ h_has_deriv_hyp_4 _ h1
  rw [((h_step_hyp_16184 N n C y hy).2.1 c₀ ⟨hy, hli⟩).2]
  show C.IsFrame y (F y) ↔ Φ (F y) ≠ 0
  rw [← lin_indep_matrix_iff_of_submodule_lem M h_step_hyp_24056 h_mem_hyp_2074]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, htan, h⟩⟩

private theorem norm_le_of_diff_on_diff_lem_6 {f : ℕ → ℂ → ℂ} {z₀ w : ℂ} {ρ m : ℝ} (hρ : 0 < ρ)
    (hf : ∀ᶠ i in atTop, DifferentiableOn ℂ (f i) (closedBall z₀ ρ) ∧ (∀ z ∈ closedBall z₀ ρ, f i z ≠ 0) ∧
      ∀ z ∈ sphere z₀ ρ, m ≤ ‖f i z‖)
    (hlim : Tendsto (fun i => f i z₀) atTop (𝓝 w)) : m ≤ ‖w‖ := by
  refine ge_of_tendsto hlim.norm ?_
  filter_upwards [hf] with i ⟨hd, coeff_ne_zero_of_val_lem, hs⟩
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (norm_nonneg _)
  have hinv : DiffContOnCl ℂ (fun z => (f i z)⁻¹) (ball z₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hρ.ne']
    exact hd.inv coeff_ne_zero_of_val_lem
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := m⁻¹)
    (fun z hz => by
      rw [frontier_ball z₀ hρ.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ hm (hs z hz))
    (subset_closure (mem_ball_self hρ))
  rw [norm_inv] at hle
  exact (inv_le_inv₀ (norm_pos_iff.2 (coeff_ne_zero_of_val_lem z₀ (mem_closedBall_self hρ.le))) hm).1 hle

private theorem matrix_linear_eventually_of_diff_on_diff_lem (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (h_step_hyp_16184 : IsSumIffPred8)
    (C : Pair N n) {X : ℕ → ℂ → Space2 N} {Y : ℂ → Space2 N} (hX : ∀ i, C.IsDisc (X i))
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) (h_tot_deg_le_hyp_96 : DifferentiableOn ℂ Y (ball 0 1))
    (h_mem_hyp_3746 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.matrix_linear_nonempty_lem_12) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∀ᶠ z in 𝓝 z₀, Y z ∈ C.tot_deg_ne_zero_lem_2) ∨ ∀ᶠ z in 𝓝 z₀, Y z ∉ C.tot_deg_ne_zero_lem_2 := by
  obtain ⟨G, hG, h_step_hyp_8628⟩ := diff_iff_lem_2 h_step_hyp_47220 h_step_hyp_16184 C (h_mem_hyp_3746 z₀ hz₀)
  obtain ⟨ε, hε, h_step_hyp_6340⟩ := Metric.mem_nhdsWithin_iff.1 h_step_hyp_8628
  have h_exists_hyp_348 : ContinuousAt Y z₀ := h_tot_deg_le_hyp_96.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
  obtain ⟨r', hr', h_step_hyp_58954⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz₀ : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1)
      (h_exists_hyp_348 (ball_mem_nhds (Y z₀) (half_pos hε))))
  set r := r' / 2 with h_step_hyp_7974
  have hr : 0 < r := half_pos hr'
  have hsub : ∀ z ∈ closedBall z₀ r, z ∈ ball (0 : ℂ) 1 ∧ Y z ∈ ball (Y z₀) (ε / 2) := fun z hz =>
    h_step_hyp_58954 (closedBall_subset_ball (half_lt_self hr') hz)
  have hunif : TendstoUniformlyOn X Y atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ (fun z hz => (hsub z hz).1)
      (isCompact_closedBall _ _)
  have hiff : ∀ y ∈ C.matrix_linear_nonempty_lem_12, dist y (Y z₀) < ε → (y ∈ C.tot_deg_ne_zero_lem_2 ↔ G y ≠ 0) := fun y hy hd => h_step_hyp_6340 ⟨hd, hy⟩
  have h_mem_hyp_2842 : ∀ z ∈ closedBall z₀ r, (Y z ∈ C.tot_deg_ne_zero_lem_2 ↔ G (Y z) ≠ 0) := fun z hz =>
    hiff _ (h_mem_hyp_3746 z (hsub z hz).1) ((mem_ball.1 (hsub z hz).2).trans (half_lt_self hε))
  have h_step_hyp_19638 : AnalyticAt ℂ (fun z => G (Y z)) z₀ :=
    (hG.comp_differentiableOn h_tot_deg_le_hyp_96).analyticAt (isOpen_ball.mem_nhds hz₀)
  rcases h_step_hyp_19638.eventually_eq_zero_or_eventually_ne_zero with h0 | coeff_ne_zero_of_val_lem
  · right
    filter_upwards [h0, closedBall_mem_nhds z₀ hr] with z hz hzr
    rw [h_mem_hyp_2842 z hzr]
    simpa using hz
  left
  suffices h_ne_zero_hyp_1506 : G (Y z₀) ≠ 0 by
    filter_upwards [(hG.continuous.continuousAt.comp h_exists_hyp_348).eventually_ne h_ne_zero_hyp_1506, closedBall_mem_nhds z₀ hr]
      with z hz hzr
    exact (h_mem_hyp_2842 z hzr).2 hz
  obtain ⟨δ, hδ, h_step_hyp_63060⟩ := Metric.mem_nhdsWithin_iff.1 coeff_ne_zero_of_val_lem
  set ρ := min (δ / 2) r with h_step_hyp_18288
  have hρ : 0 < ρ := lt_min (half_pos hδ) hr
  have h_step_hyp_52550 : ∀ z ∈ sphere z₀ ρ, G (Y z) ≠ 0 := by
    intro z hz
    have hzρ : dist z z₀ = ρ := mem_sphere.1 hz
    refine h_step_hyp_63060 ⟨?_, ?_⟩
    · rw [mem_ball, hzρ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro h
      rw [mem_singleton_iff.1 h, dist_self] at hzρ
      exact hρ.ne hzρ
  have hρr : closedBall z₀ ρ ⊆ closedBall z₀ r := closedBall_subset_closedBall (min_le_right _ _)
  have hcont : ContinuousOn (fun z => ‖G (Y z)‖) (sphere z₀ ρ) :=
    (hG.continuous.comp_continuousOn (h_tot_deg_le_hyp_96.continuousOn.mono fun z hz =>
      (hsub z (hρr (sphere_subset_closedBall hz))).1)).norm
  obtain ⟨w, hw, h_step_hyp_13978⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) hcont
  set m := ‖G (Y w)‖ with h_eq_hyp_2040
  have hm : 0 < m := norm_pos_iff.2 (h_step_hyp_52550 w hw)
  have h_det_hyp_70 : UniformContinuousOn G (closedBall (Y z₀) ε) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hG.continuous.continuousOn
  obtain ⟨η, hη, h_step_hyp_84⟩ := Metric.uniformContinuousOn_iff.1 h_det_hyp_70 (m / 2) (half_pos hm)
  have h_eq_hyp_3334 := Metric.tendstoUniformlyOn_iff.1 hunif (min η (ε / 2)) (lt_min hη (half_pos hε))
  have h_eq_hyp_322 : m / 2 ≤ ‖G (Y z₀)‖ := by
    refine norm_le_of_diff_on_diff_lem_6 (f := fun i z => G (X i z)) hρ ?_
      ((hG.continuous.tendsto _).comp (hconv.tendsto_at hz₀))
    filter_upwards [h_eq_hyp_3334] with i hi
    have h_step_hyp_38152 : ∀ z ∈ closedBall z₀ r, dist (X i z) (Y z₀) < ε := fun z hz =>
      calc dist (X i z) (Y z₀) ≤ dist (X i z) (Y z) + dist (Y z) (Y z₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          gcongr
          · rw [dist_comm]; exact (hi z hz).trans_le (min_le_right _ _)
          · exact mem_ball.1 (hsub z hz).2
        _ = ε := add_halves ε
    refine ⟨hG.comp_differentiableOn ((hX i).1.mono fun z hz => (hsub z (hρr hz)).1), fun z hz => ?_,
      fun z hz => ?_⟩
    · have core_arithmetic_prop_lem_2620 := (hX i).2 z (hsub z (hρr hz)).1
      exact (hiff _ core_arithmetic_prop_lem_2620.1 (h_step_hyp_38152 z (hρr hz))).1 core_arithmetic_prop_lem_2620
    · have hz' := hρr (sphere_subset_closedBall hz)
      have hd : dist (G (Y z)) (G (X i z)) < m / 2 :=
        h_step_hyp_84 _ (mem_closedBall.2 ((mem_ball.1 (hsub z hz').2).le.trans (half_le_self hε.le))) _
          (mem_closedBall.2 (h_step_hyp_38152 z hz').le) ((hi z hz').trans_le (min_le_left _ _))
      have h_norm_le_hyp_160 : m ≤ ‖G (Y z)‖ := h_step_hyp_13978 hz
      have := norm_sub_norm_le (G (Y z)) (G (X i z))
      rw [← dist_eq_norm] at this
      linarith
  exact norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm) h_eq_hyp_322)

theorem diff_on_diff_eq_lem_30 : IsCoreArithmeticEqPred2162 := by
  intro h_step_hyp_47220 h_step_hyp_16184 N n C X Y hX hconv h_mem_hyp_2608 h_eq_zero_hyp_18
  have h_tot_deg_le_hyp_96 : DifferentiableOn ℂ Y (ball 0 1) :=
    hconv.differentiableOn (Eventually.of_forall fun i => (hX i).1) isOpen_ball
  have h_mem_hyp_3746 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.matrix_linear_nonempty_lem_12 := by
    intro z hz
    refine ⟨h_mem_hyp_2608 z hz, fun j => ?_⟩
    have h := ((MvPolynomial.continuous_eval (C.eqn j)).tendsto (Y z)).comp (hconv.tendsto_at hz)
    have h0 : ∀ i, MvPolynomial.eval (X i z) (C.eqn j) = 0 := fun i => ((hX i).2 z hz).1.2 j
    simp only [Function.comp_def, h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have h_mem_hyp_1630 := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
    matrix_linear_eventually_of_diff_on_diff_lem h_step_hyp_47220 h_step_hyp_16184 C hX hconv h_tot_deg_le_hyp_96 h_mem_hyp_3746 hz
  refine ⟨h_tot_deg_le_hyp_96, fun z hz => ?_⟩
  by_contra h_mem_hyp_3560
  have witt_subspace_prop_lem_538 : ∀ᶠ w in 𝓝 z, Y w ∉ C.tot_deg_ne_zero_lem_2 := (h_mem_hyp_1630 z hz).resolve_left fun h => h_mem_hyp_3560 h.self_of_nhds
  have h_eventually_hyp_70 : ∀ᶠ w in 𝓝 (0 : ℂ), Y w ∈ C.tot_deg_ne_zero_lem_2 :=
    (h_mem_hyp_1630 0 (mem_ball_self one_pos)).resolve_right fun h => h.self_of_nhds h_eq_zero_hyp_18
  obtain ⟨w, -, hwu, hwv⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∈ C.tot_deg_ne_zero_lem_2))
    (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∉ C.tot_deg_ne_zero_lem_2)) (fun z hz => h_mem_hyp_1630 z hz)
    ⟨0, mem_ball_self one_pos, h_eventually_hyp_70⟩ ⟨z, hz, witt_subspace_prop_lem_538⟩
  exact (hwv : ∀ᶠ w in 𝓝 w, Y w ∉ C.tot_deg_ne_zero_lem_2).self_of_nhds (hwu : ∀ᶠ w in 𝓝 w, Y w ∈ C.tot_deg_ne_zero_lem_2).self_of_nhds

end Arithmetic2.Hyperbolic.Log2
