import Proofs.General.AuxLemmas649

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private theorem matrix_det_of_linear_map_lem {m : ℕ} (M : AuxStruct22 N →ₗ[ℂ] AuxStruct22 m) :
    Differentiable ℂ fun B : Fin m → AuxStruct22 N => (Matrix.of fun a b => M (B b) a).det := by
  have hM : ∀ a b, Differentiable ℂ fun B : Fin m → AuxStruct22 N => M (B b) a := fun a b =>
    (differentiable_apply a).comp ((LinearMap.toContinuousLinearMap M).differentiable.comp (differentiable_apply b))
  have aux_sym_8200 : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
      Differentiable ℂ fun B : Fin m → AuxStruct22 N => ∏ i ∈ s, M (B i) (σ i) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hM _ _).mul ih
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact Differentiable.fun_sum fun σ _ => (aux_sym_8200 σ Finset.univ).const_smul _

private theorem matrix_det_iff_of_submodule_lem {m : ℕ} (M : AuxStruct22 N →ₗ[ℂ] AuxStruct22 m)
    {J B : Fin m → AuxStruct22 N} (aux_sym_5952 : (Matrix.of fun a b => M (J b) a).det ≠ 0)
    (hB : ∀ b, B b ∈ Submodule.span ℂ (Set.range J)) :
    LinearIndependent ℂ B ↔ (Matrix.of fun a b => M (B b) a).det ≠ 0 := by
  have key : ∀ A : Fin m → AuxStruct22 N,
      LinearIndependent ℂ (fun b => M (A b)) ↔ (Matrix.of fun a b => M (A b) a).det ≠ 0 := by
    intro A
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    rfl
  have h_step_24572 := (key J).2 aux_sym_5952
  rw [← key]
  refine ⟨fun hBi => hBi.map ?_, fun h => h.of_comp M⟩
  rw [Submodule.disjoint_def]
  intro v aux_sym_6589 h_step_54861
  have h_step_4865 : v ∈ Submodule.span ℂ (Set.range J) := Submodule.span_le.2 (Set.range_subset_iff.2 hB) aux_sym_6589
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h_step_4865
  have hsum : ∑ i, w i • M (J i) = 0 := by simpa [map_sum, map_smul] using h_step_54861
  have hw := Fintype.linearIndependent_iff.1 h_step_24572 w hsum
  simp [hw]

private theorem complex_deriv_iff_lem_5 (h_step_41740 : complexDef_582) (h_step_14264 : auxDef_3803) (C : Pair N n)
    {y₀ : AuxStruct22 N} (hy₀ : y₀ ∈ C.aux_sym_8060) :
    ∃ G : AuxStruct22 N → ℂ, Differentiable ℂ G ∧ ∀ᶠ y in 𝓝[C.aux_sym_8060] y₀, (y ∈ C.aux_decl_300 ↔ G y ≠ 0) := by
  obtain ⟨-, -, hcone⟩ := h_step_41740 N n C.toCone
  obtain ⟨-, ⟨V, hV⟩, -, h_step_206, hcover⟩ := hcone y₀ hy₀
  obtain ⟨χ, hχ, h_step_35628, aux_sym_5952⟩ := h_step_206 V hV
  have h_step_30991 : χ 0 = y₀ := by simpa [complexDerivDef_41] using congrFun h_step_35628 0
  obtain ⟨⟨c₀, hc₀⟩, -⟩ := h_step_14264 N n C y₀ hy₀
  have h_step_24572 : LinearIndependent ℂ (complexDerivDef_41 χ 0) := h_step_35628 ▸ hV.2.2
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ (complexDerivDef_41 χ 0))
    (LinearMap.ker_eq_bot'.2 fun w hw => funext (Fintype.linearIndependent_iff.1 h_step_24572 w
      (by simpa [Fintype.linearCombination_apply] using hw)))
  set Φ : (Fin (n + 1) → AuxStruct22 N) → ℂ := fun B => (Matrix.of fun a b => M (B b) a).det with hΦ
  have h_step_26462 : Differentiable ℂ Φ := matrix_det_of_linear_map_lem M
  have h_step_6692 : Φ (complexDerivDef_41 χ 0) ≠ 0 := by
    have h1 : (Matrix.of fun a b => M (complexDerivDef_41 χ 0 b) a) = 1 := by
      ext a b
      have h := LinearMap.congr_fun hM (Pi.single b 1)
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at h
      simp [h, Matrix.one_apply, Pi.single_apply]
    simp [hΦ, h1]
  have h_step_21458 : ContinuousAt (complexDerivDef_41 χ) 0 := by
    refine continuousAt_pi.2 (Fin.cases ?_ fun j => ?_)
    · simpa [complexDerivDef_41] using hχ.continuousAt
    · simp only [complexDerivDef_41, Fin.cons_succ]
      exact hχ.fderiv.continuousAt.clm_apply continuousAt_const
  have hW : ∀ᶠ t in 𝓝 (0 : AuxStruct22 n), Φ (complexDerivDef_41 χ t) ≠ 0 ∧ C.AuxNs564 (χ t) (complexDerivDef_41 χ t) :=
    ((h_step_26462.continuous.continuousAt.comp h_step_21458).eventually_ne h_step_6692).and aux_sym_5952
  have h_step_42453 := hcover χ 0 hχ h_step_30991 aux_sym_5952 _ hW
  set F : AuxStruct22 N → Fin (n + 1) → AuxStruct22 N := fun y => Fin.cons y fun j => aux_decl_119 C.field y (c₀ j) with hF
  have aux_sym_8159 : ∀ p : MvPolynomial (Fin N) ℂ, Differentiable ℂ fun y : AuxStruct22 N => MvPolynomial.eval y p :=
    fun p => differentiableOn_univ.1 (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn
  have h_step_55963 : Differentiable ℂ F := by
    refine differentiable_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp [hF]
    · simp only [hF, Fin.cons_succ]
      exact differentiable_pi.2 fun l =>
        Differentiable.fun_sum fun i _ => (differentiable_const _).mul (aux_sym_8159 _)
  have h_step_27226 : ∀ᶠ y in 𝓝 y₀, LinearIndependent ℂ (C.aux_sym_77 y c₀) := by
    have hcont : Continuous fun y => C.aux_sym_77 y c₀ := by
      refine continuous_pi (Fin.cases ?_ fun j => ?_)
      · simp only [Pair.aux_sym_77, Fin.cons_zero]
        exact continuous_pi fun a => MvPolynomial.continuous_eval _
      · simp only [Pair.aux_sym_77, Fin.cons_succ]
        exact continuous_pi fun l =>
          continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)
    exact hcont.continuousAt.eventually hc₀.2.eventually
  refine ⟨fun y => Φ (F y), h_step_26462.comp h_step_55963, ?_⟩
  filter_upwards [h_step_42453, nhdsWithin_le_nhds h_step_27226, self_mem_nhdsWithin] with y ⟨t, ⟨h_step_21322, h_step_14620⟩, c, hyc⟩ hli hy
  have h_step_23817 := C.fibre y hy
  have htan : ∀ b, C.AuxNs410 y (F y b) := by
    refine Fin.cases ?_ fun j => ?_
    · obtain ⟨c', hc', -⟩ := h_step_23817.2.2.2.1
      have h := h_step_23817.1 c'
      rw [hc'] at h
      exact h
    · exact h_step_23817.1 (c₀ j)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (by simp [hyc])
  have h_step_26873 : ∀ b, F y b ∈ Submodule.span ℂ (Set.range (complexDerivDef_41 χ t)) := fun b => by
    have h1 : C.AuxNs410 (χ t) (F y b) := by
      have h := ((hcone y hy).1 c⁻¹ (inv_ne_zero hc)).2 _ (htan b)
      have h' : c⁻¹ • y = χ t := by rw [hyc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rwa [h'] at h
    exact (hcone (χ t) h_step_14620.1).2.2.1 _ h_step_14620 _ h1
  rw [((h_step_14264 N n C y hy).2.1 c₀ ⟨hy, hli⟩).2]
  show C.AuxNs564 y (F y) ↔ Φ (F y) ≠ 0
  rw [← matrix_det_iff_of_submodule_lem M h_step_21322 h_step_26873]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, htan, h⟩⟩

private theorem norm_le_of_complex_deriv_lem_4 {f : ℕ → ℂ → ℂ} {z₀ w : ℂ} {ρ m : ℝ} (hρ : 0 < ρ)
    (hf : ∀ᶠ i in atTop, DifferentiableOn ℂ (f i) (closedBall z₀ ρ) ∧ (∀ z ∈ closedBall z₀ ρ, f i z ≠ 0) ∧
      ∀ z ∈ sphere z₀ ρ, m ≤ ‖f i z‖)
    (hlim : Tendsto (fun i => f i z₀) atTop (𝓝 w)) : m ≤ ‖w‖ := by
  refine ge_of_tendsto hlim.norm ?_
  filter_upwards [hf] with i ⟨hd, aux_sym_8036, hs⟩
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (norm_nonneg _)
  have hinv : DiffContOnCl ℂ (fun z => (f i z)⁻¹) (ball z₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hρ.ne']
    exact hd.inv aux_sym_8036
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := m⁻¹)
    (fun z hz => by
      rw [frontier_ball z₀ hρ.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ hm (hs z hz))
    (subset_closure (mem_ball_self hρ))
  rw [norm_inv] at hle
  exact (inv_le_inv₀ (norm_pos_iff.2 (aux_sym_8036 z₀ (mem_closedBall_self hρ.le))) hm).1 hle

private theorem eventually_nhds_mem_of_complex_lem_2 (h_step_41740 : complexDef_582) (h_step_14264 : auxDef_3803)
    (C : Pair N n) {X : ℕ → ℂ → AuxStruct22 N} {Y : ℂ → AuxStruct22 N} (hX : ∀ i, C.AuxNs2932 (X i))
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) (h_step_53363 : DifferentiableOn ℂ Y (ball 0 1))
    (h_step_48024 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.aux_sym_8060) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∀ᶠ z in 𝓝 z₀, Y z ∈ C.aux_decl_300) ∨ ∀ᶠ z in 𝓝 z₀, Y z ∉ C.aux_decl_300 := by
  obtain ⟨G, hG, h_step_7593⟩ := complex_deriv_iff_lem_5 h_step_41740 h_step_14264 C (h_step_48024 z₀ hz₀)
  obtain ⟨ε, hε, h_step_5541⟩ := Metric.mem_nhdsWithin_iff.1 h_step_7593
  have h_step_43800 : ContinuousAt Y z₀ := h_step_53363.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
  obtain ⟨r', hr', h_step_52180⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz₀ : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1)
      (h_step_43800 (ball_mem_nhds (Y z₀) (half_pos hε))))
  set r := r' / 2 with h_step_7004
  have hr : 0 < r := half_pos hr'
  have hsub : ∀ z ∈ closedBall z₀ r, z ∈ ball (0 : ℂ) 1 ∧ Y z ∈ ball (Y z₀) (ε / 2) := fun z hz =>
    h_step_52180 (closedBall_subset_ball (half_lt_self hr') hz)
  have hunif : TendstoUniformlyOn X Y atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ (fun z hz => (hsub z hz).1)
      (isCompact_closedBall _ _)
  have hiff : ∀ y ∈ C.aux_sym_8060, dist y (Y z₀) < ε → (y ∈ C.aux_decl_300 ↔ G y ≠ 0) := fun y hy hd => h_step_5541 ⟨hd, hy⟩
  have h_step_36859 : ∀ z ∈ closedBall z₀ r, (Y z ∈ C.aux_decl_300 ↔ G (Y z) ≠ 0) := fun z hz =>
    hiff _ (h_step_48024 z (hsub z hz).1) ((mem_ball.1 (hsub z hz).2).trans (half_lt_self hε))
  have h_step_17389 : AnalyticAt ℂ (fun z => G (Y z)) z₀ :=
    (hG.comp_differentiableOn h_step_53363).analyticAt (isOpen_ball.mem_nhds hz₀)
  rcases h_step_17389.eventually_eq_zero_or_eventually_ne_zero with h0 | aux_sym_8036
  · right
    filter_upwards [h0, closedBall_mem_nhds z₀ hr] with z hz hzr
    rw [h_step_36859 z hzr]
    simpa using hz
  left
  suffices h_step_41509 : G (Y z₀) ≠ 0 by
    filter_upwards [(hG.continuous.continuousAt.comp h_step_43800).eventually_ne h_step_41509, closedBall_mem_nhds z₀ hr]
      with z hz hzr
    exact (h_step_36859 z hzr).2 hz
  obtain ⟨δ, hδ, h_step_55829⟩ := Metric.mem_nhdsWithin_iff.1 aux_sym_8036
  set ρ := min (δ / 2) r with h_step_16157
  have hρ : 0 < ρ := lt_min (half_pos hδ) hr
  have h_step_46513 : ∀ z ∈ sphere z₀ ρ, G (Y z) ≠ 0 := by
    intro z hz
    have hzρ : dist z z₀ = ρ := mem_sphere.1 hz
    refine h_step_55829 ⟨?_, ?_⟩
    · rw [mem_ball, hzρ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro h
      rw [mem_singleton_iff.1 h, dist_self] at hzρ
      exact hρ.ne hzρ
  have hρr : closedBall z₀ ρ ⊆ closedBall z₀ r := closedBall_subset_closedBall (min_le_right _ _)
  have hcont : ContinuousOn (fun z => ‖G (Y z)‖) (sphere z₀ ρ) :=
    (hG.continuous.comp_continuousOn (h_step_53363.continuousOn.mono fun z hz =>
      (hsub z (hρr (sphere_subset_closedBall hz))).1)).norm
  obtain ⟨w, hw, h_step_12330⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) hcont
  set m := ‖G (Y w)‖ with h_step_11530
  have hm : 0 < m := norm_pos_iff.2 (h_step_46513 w hw)
  have h_step_38913 : UniformContinuousOn G (closedBall (Y z₀) ε) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hG.continuous.continuousOn
  obtain ⟨η, hη, h_step_62⟩ := Metric.uniformContinuousOn_iff.1 h_step_38913 (m / 2) (half_pos hm)
  have h_step_18966 := Metric.tendstoUniformlyOn_iff.1 hunif (min η (ε / 2)) (lt_min hη (half_pos hε))
  have h_step_2030 : m / 2 ≤ ‖G (Y z₀)‖ := by
    refine norm_le_of_complex_deriv_lem_4 (f := fun i z => G (X i z)) hρ ?_
      ((hG.continuous.tendsto _).comp (hconv.tendsto_at hz₀))
    filter_upwards [h_step_18966] with i hi
    have h_step_33693 : ∀ z ∈ closedBall z₀ r, dist (X i z) (Y z₀) < ε := fun z hz =>
      calc dist (X i z) (Y z₀) ≤ dist (X i z) (Y z) + dist (Y z) (Y z₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          gcongr
          · rw [dist_comm]; exact (hi z hz).trans_le (min_le_right _ _)
          · exact mem_ball.1 (hsub z hz).2
        _ = ε := add_halves ε
    refine ⟨hG.comp_differentiableOn ((hX i).1.mono fun z hz => (hsub z (hρr hz)).1), fun z hz => ?_,
      fun z hz => ?_⟩
    · have aux_sym_7472 := (hX i).2 z (hsub z (hρr hz)).1
      exact (hiff _ aux_sym_7472.1 (h_step_33693 z (hρr hz))).1 aux_sym_7472
    · have hz' := hρr (sphere_subset_closedBall hz)
      have hd : dist (G (Y z)) (G (X i z)) < m / 2 :=
        h_step_62 _ (mem_closedBall.2 ((mem_ball.1 (hsub z hz').2).le.trans (half_le_self hε.le))) _
          (mem_closedBall.2 (h_step_33693 z hz').le) ((hi z hz').trans_le (min_le_left _ _))
      have h_step_51707 : m ≤ ‖G (Y z)‖ := h_step_12330 hz
      have := norm_sub_norm_le (G (Y z)) (G (X i z))
      rw [← dist_eq_norm] at this
      linarith
  exact norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm) h_step_2030)

theorem aux_lem_18217 : auxDef_10263 := by
  intro h_step_41740 h_step_14264 N n C X Y hX hconv h_step_33655 h_step_5343
  have h_step_53363 : DifferentiableOn ℂ Y (ball 0 1) :=
    hconv.differentiableOn (Eventually.of_forall fun i => (hX i).1) isOpen_ball
  have h_step_48024 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.aux_sym_8060 := by
    intro z hz
    refine ⟨h_step_33655 z hz, fun j => ?_⟩
    have h := ((MvPolynomial.continuous_eval (C.eqn j)).tendsto (Y z)).comp (hconv.tendsto_at hz)
    have h0 : ∀ i, MvPolynomial.eval (X i z) (C.eqn j) = 0 := fun i => ((hX i).2 z hz).1.2 j
    simp only [Function.comp_def, h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have h_step_20294 := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
    eventually_nhds_mem_of_complex_lem_2 h_step_41740 h_step_14264 C hX hconv h_step_53363 h_step_48024 hz
  refine ⟨h_step_53363, fun z hz => ?_⟩
  by_contra h_step_45960
  have aux_sym_6080 : ∀ᶠ w in 𝓝 z, Y w ∉ C.aux_decl_300 := (h_step_20294 z hz).resolve_left fun h => h_step_45960 h.self_of_nhds
  have h_step_12569 : ∀ᶠ w in 𝓝 (0 : ℂ), Y w ∈ C.aux_decl_300 :=
    (h_step_20294 0 (mem_ball_self one_pos)).resolve_right fun h => h.self_of_nhds h_step_5343
  obtain ⟨w, -, hwu, hwv⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∈ C.aux_decl_300))
    (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∉ C.aux_decl_300)) (fun z hz => h_step_20294 z hz)
    ⟨0, mem_ball_self one_pos, h_step_12569⟩ ⟨z, hz, aux_sym_6080⟩
  exact (hwv : ∀ᶠ w in 𝓝 w, Y w ∉ C.aux_decl_300).self_of_nhds (hwu : ∀ᶠ w in 𝓝 w, Y w ∈ C.aux_decl_300).self_of_nhds

end aux_sym_5167.AuxNs5459.AuxNs376
