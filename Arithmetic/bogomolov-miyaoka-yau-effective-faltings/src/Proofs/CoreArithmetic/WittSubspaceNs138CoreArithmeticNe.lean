import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Hyperbolic (Space2 matrixNormSumDef)
open MatrixLinearNs110

private lemma core_arithmetic_ne_of_norm_lem {g : ℂ → ℂ} (hg : MeromorphicAt g 0) {C : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ C) : ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ g =ᶠ[𝓝[≠] 0] g' := by
  rw [← hg.meromorphicOrderAt_nonneg_iff]
  by_contra h
  have ht := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 h)
  rw [← tendsto_norm_atTop_iff_cobounded] at ht
  obtain ⟨s, hs, hs'⟩ := (hb.and_eventually (ht.eventually (eventually_gt_atTop C))).exists
  exact absurd hs (not_le.2 hs')

private lemma core_arithmetic_ne_lem_150 {n : ℕ} {ζ : ℂ → Space2 n}
    (hζ : ∀ i, MeromorphicAt (fun s => ζ s i) 0) {c : Space2 n} {r : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball c r) :
    ∃ ζ' : ℂ → Space2 n, AnalyticAt ℂ ζ' 0 ∧ ζ =ᶠ[𝓝[≠] 0] ζ' := by
  have hi : ∀ i, ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ (fun s => ζ s i) =ᶠ[𝓝[≠] 0] g' := fun i =>
    core_arithmetic_ne_of_norm_lem (hζ i) (C := ‖c‖ + r) (hb.mono fun s hs => by
      have h1 : ‖ζ s i‖ ≤ ‖ζ s‖ := norm_le_pi_norm (ζ s) i
      have h2 : ‖ζ s‖ ≤ ‖c‖ + ‖ζ s - c‖ := by
        simpa using norm_add_le c (ζ s - c)
      have h3 : ‖ζ s - c‖ < r := by simpa [dist_eq_norm] using hs
      linarith)
  choose g' hg' h_norm_hyp_92 using hi
  refine ⟨fun s i => g' i s, AnalyticAt.pi hg', ?_⟩
  exact ((Filter.eventually_all.2 h_norm_hyp_92).mono fun s hs => funext hs)

private lemma core_arithmetic_ne_of_cont_lem (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {n : ℕ} {X : Type} [TopologicalSpace X] {V : MatrixLinearNs626 X n}
    (hV : V.IsMvpolyPolyAbsNeZeroPred2) {O : Set (Space2 n)} {ι : Space2 n → X} (hι : V.IsDiffOnDiffMemPred O ι) {σ : ℂ → X} {ζ : ℂ → Space2 n}
    (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s)
    (hf : ∃ᶠ s in 𝓝[≠] (0 : ℂ), σ s = ι (ζ s)) : σ =ᶠ[𝓝[≠] 0] ι ∘ ζ := by
  have : T2Space V.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.mass n X V hV).1.1
  have hloc := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X V hV).2.2.2.1 O ι hι
  obtain ⟨ε, hε, hD⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hσ)
  set D : Set ℂ := ball 0 ε \ {0} with h_step_hyp_8568
  have h_step_hyp_48892 : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hP : ∀ s ∈ D, ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s :=
    fun s hs => hD s hs.1 hs.2
  have h_submodule_mem_hyp_80 : D ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin.2 ⟨ball 0 ε, isOpen_ball, mem_ball_self hε, fun x hx => ⟨hx.1, hx.2⟩⟩
  have h_step_hyp_3686 : IsPreconnected D := by
    have h_step_hyp_6472 : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 ε ×ˢ univ) = D := by
      ext s
      constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
        have hn : ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        refine ⟨by simp only [mem_ball, dist_zero_right]; rw [hn]; exact ht.2, fun h0 => ?_⟩
        have h_deriv_hyp_28 : (t : ℂ) * Complex.exp (θ * Complex.I) = 0 := h0
        rw [h_deriv_hyp_28, norm_zero] at hn
        linarith [ht.1]
      · rintro ⟨hs, hs0⟩
        refine ⟨(‖s‖, Complex.arg s), ⟨⟨norm_pos_iff.2 hs0, by simpa using hs⟩, mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I s
    rw [← h_step_hyp_6472]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn (by fun_prop))
  set u := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' = ι (ζ s')} with h_step_hyp_42056
  set v := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' ≠ ι (ζ s')} with h_step_hyp_52626
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have core_arithmetic_eq_lem_15176 : IsOpen v := isOpen_setOfPred_eventually_nhds
  have huv : Disjoint u v := Set.disjoint_left.2 fun s h1 h2 =>
    (h1.and h2).self_of_nhds.2 (h1.and h2).self_of_nhds.1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s ∈ D, ∀ᶠ s' in 𝓝 s, s' ∈ D := fun s hs => h_step_hyp_48892.mem_nhds hs
  have h_abs_lt_hyp_28 : ∀ s ∈ D, Tendsto σ (𝓝 s) (𝓝[V.Ω] (σ s)) := fun s hs =>
    tendsto_nhdsWithin_iff.2 ⟨(hP s hs).1.tendsto, (matrix_linear_eq_of_mvpoly_poly_lem_12 s hs).mono fun s' h => (hP s' h).2.1⟩
  have h_step_hyp_3974 : ∀ s ∈ D, Tendsto (ι ∘ ζ) (𝓝 s) (𝓝[V.Ω] (ι (ζ s))) := fun s hs => by
    have hc : ContinuousAt ι (ζ s) := hι.2.1.continuousAt (hι.1.mem_nhds (hP s hs).2.2.2.1)
    refine tendsto_nhdsWithin_iff.2 ⟨(hc.comp (hP s hs).2.2.2.2).tendsto, (matrix_linear_eq_of_mvpoly_poly_lem_12 s hs).mono fun s' h => ?_⟩
    exact (hι.2.2 _ (hP s' h).2.2.2.1).1
  have hcover : D ⊆ u ∪ v := by
    intro s hs
    by_cases he : σ s = ι (ζ s)
    · left
      have ht := h_abs_lt_hyp_28 s hs
      rw [he] at ht
      filter_upwards [ht.eventually (hloc (ζ s) (hP s hs).2.2.2.1), matrix_linear_eq_of_mvpoly_poly_lem_12 s hs] with s' h1 h2
      rw [← (hP s' h2).2.2.1]
      exact h1.symm
    · right
      have ha : σ s ∈ V.Ω := (hP s hs).2.1
      have hb : ι (ζ s) ∈ V.Ω := (hι.2.2 _ (hP s hs).2.2.2.1).1
      have coeff_ne_zero_of_val_lem : (⟨σ s, ha⟩ : V.Ω) ≠ ⟨ι (ζ s), hb⟩ := fun h => he (congrArg Subtype.val h)
      have hd := disjoint_nhds_nhds.2 coeff_ne_zero_of_val_lem
      rw [← Filter.disjoint_map Subtype.val_injective, map_nhds_subtype_val, map_nhds_subtype_val] at hd
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hd
      filter_upwards [h_abs_lt_hyp_28 s hs hA, h_step_hyp_3974 s hs hB] with s' h1 h2 h
      exact Set.disjoint_left.1 hAB h1 (by rw [h]; exact h2)
  obtain ⟨s₀, h_eq_hyp_3274, h_step_hyp_3460⟩ := (hf.and_eventually h_submodule_mem_hyp_80).exists
  have h_mvpoly_poly_ne_zero_hyp_16 : s₀ ∈ u := by
    rcases hcover h_step_hyp_3460 with h | h
    · exact h
    · exact absurd h_eq_hyp_3274 h.self_of_nhds
  have hsub := h_step_hyp_3686.subset_left_of_subset_union hu core_arithmetic_eq_lem_15176 huv hcover ⟨s₀, h_step_hyp_3460, h_mvpoly_poly_ne_zero_hyp_16⟩
  filter_upwards [h_submodule_mem_hyp_80] with s hs using (hsub hs).self_of_nhds

private lemma prod_exists_lem_10 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {n N : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n}
    (hU : U.IsMatrixLinearEqPred1430) {k : Fin N → X → ℂ} (hk : ∀ γ, U.MatrixLinearNs1264 (k γ)) (coeff_ne_zero_of_val_lem : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0) :
    U.MatrixLinearNs1264 (fun x => ∏ γ, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ, k γ x ≠ 0 := by
  have hml := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X U hU.1
  have polynomial_rings_eq_lem_5442 := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1
  suffices h : ∀ s : Finset (Fin N), U.MatrixLinearNs1264 (fun x => ∏ γ ∈ s, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ ∈ s, k γ x ≠ 0 from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hU.2.nonempty
    refine ⟨?_, x, hx, by simp⟩
    have h1 := hml.1 1
    simp only [map_one] at h1
    simpa using h1
  | insert a s ha ih =>
    obtain ⟨hP, x₀, hx₀, h_step_hyp_45262⟩ := ih
    simp only [Finset.prod_insert ha]
    refine ⟨(hml.2.1 _ _ (hk a) hP).2, ?_⟩
    have polynomial_rings_eq_lem_148 := (polynomial_rings_eq_lem_5442.2.2.2.2.2.2.1 hU.2.isPreconnected (k a) (hk a).1 (coeff_ne_zero_of_val_lem a)).1 hx₀
    have hPc := polynomial_rings_eq_lem_5442.2.2.2.2.2.1 _ hP.1 x₀ hx₀
    rw [mem_closure_iff_nhdsWithin_neBot] at polynomial_rings_eq_lem_148
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | k a x ≠ 0}] x₀, x ∈ {x ∈ U.Ω | k a x ≠ 0} ∧ ∏ γ ∈ s, k γ x ≠ 0 :=
      Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_mono _ (fun x hx => hx.1) (hPc.eventually (eventually_ne_nhds h_step_hyp_45262)))
    obtain ⟨x, ⟨hxU, hxk⟩, hxP⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
    exact ⟨x, hxU, mul_ne_zero hxk hxP⟩

theorem core_arithmetic_eq_lem_468 : IsCoreArithmeticEqPred2090 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 val_fld_4028 n N X _ U T hU hT
  have hS : U.IsMvpolyPolyAbsNeZeroPred2 := hU.1
  have hch : ∀ γ, ∃ h, U.MatrixLinearNs1264 h ∧ (T γ).V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧
      ∀ i, ∃ f, U.MatrixLinearNs1264 f ∧ ∀ x ∈ (T γ).V.Ω, (T γ).V.p x i * h x = f x := fun γ => (hT.1 γ).1.2.2.1
  choose k artin_galois_eq_lem_8704 h_step_hyp_41054 hkf using hch
  choose f hfm hfe using hkf
  have h_ne_hyp_406 : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hT.1 γ).1.2.1
    rw [h_step_hyp_41054 γ] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨absDef_164, coeff_ne_zero_of_val_lem⟩ := prod_exists_lem_10 witt_subspace_eq_of_mvpoly_poly_lem_350 hU artin_galois_eq_lem_8704 h_ne_hyp_406
  refine ⟨fun x => ∏ γ, k γ x, absDef_164, coeff_ne_zero_of_val_lem, fun σ hσ hfr => ?_⟩
  have h_step_hyp_44144 := (val_fld_4028 n X U hS).1 σ hσ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ γ, k γ (σ s) ≠ 0 := by
    rcases (h_step_hyp_44144.1 _ absDef_164).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨s, hs, hs'⟩ := (hfr.and_eventually h).exists
      exact absurd hs' hs
    · exact h
  have core_arithmetic_prop_lem_2620 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ γ, σ s ∈ (T γ).V.Ω := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hσ.1] with s hs hs'
    refine ⟨hs'.1, hs'.2, fun γ => ?_⟩
    rw [h_step_hyp_41054 γ]
    exact ⟨hs'.2, Finset.prod_ne_zero_iff.1 hs γ (Finset.mem_univ γ)⟩
  obtain ⟨γ, h_frequently_hyp⟩ : ∃ γ, ∃ᶠ s in 𝓝[≠] (0 : ℂ),
      (T γ).V.p (σ s) ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p (σ s)) = σ s := by
    by_contra hno
    rw [not_exists] at hno
    have core_arithmetic_eq_lem_7230 := Filter.eventually_all.2 fun γ => Filter.not_frequently.1 (hno γ)
    obtain ⟨s, hs, hs'⟩ := (core_arithmetic_prop_lem_2620.and core_arithmetic_eq_lem_7230).exists
    obtain ⟨γ, hγ⟩ := hT.2 (σ s) hs.2.1 hs.2.2
    exact hs' γ hγ
  set W := (T γ).V with h_eq_hyp_5796
  have hW : W.IsMvpolyPolyAbsNeZeroPred2 := (hT.1 γ).1.1
  have hr : 0 < (T γ).r := (hT.1 γ).2.1
  have h_step_hyp_58956 : ∀ i, MeromorphicAt (fun s => W.p (σ s) i) 0 := fun i => by
    refine ((h_step_hyp_44144.1 _ (hfm γ i)).div (h_step_hyp_44144.1 _ (artin_galois_eq_lem_8704 γ))).congr ?_
    filter_upwards [core_arithmetic_prop_lem_2620] with s hs
    have core_arithmetic_exists_lem_758 : k γ (σ s) ≠ 0 := by
      have := hs.2.2 γ
      rw [h_step_hyp_41054 γ] at this
      exact this.2
    simp only [Pi.div_apply, Function.comp_apply]
    rw [← hfe γ i _ (hs.2.2 γ), mul_div_cancel_right₀ _ core_arithmetic_exists_lem_758]
  obtain ⟨ζ, hζ, h_step_hyp_5916⟩ := core_arithmetic_ne_lem_150 h_step_hyp_58956 (h_frequently_hyp.mono fun s hs => hs.1)
  have h_frequently_hyp_2 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (ζ s) = σ s :=
    (h_frequently_hyp.and_eventually h_step_hyp_5916).mono fun s hs => by rw [← hs.2]; exact hs.1
  have prop_fld_972 : ζ 0 ∈ closedBall (T γ).c (T γ).r :=
    isClosed_closedBall.mem_of_frequently_of_tendsto (h_frequently_hyp_2.mono fun s hs => ball_subset_closedBall hs.1)
      (hζ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h_mem_hyp_506 : ζ 0 ∈ ball (T γ).c (2 * (T γ).r) := closedBall_subset_ball (by linarith) prop_fld_972
  have h_step_hyp_47996 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (2 * (T γ).r) ∧ ContinuousAt ζ s :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hζ.continuousAt.eventually_mem (isOpen_ball.mem_nhds h_mem_hyp_506)).and
        (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt))
  have core_arithmetic_eq_lem_7230 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ W.Ω ∧ W.p (σ s) = ζ s ∧ ζ s ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 ∧
      ContinuousAt ζ s := by
    filter_upwards [core_arithmetic_prop_lem_2620, h_step_hyp_5916, h_step_hyp_47996] with s hs artin_galois_eq_lem_7136 hsn
    refine ⟨hs.1, hs.2.2 γ, artin_galois_eq_lem_7136, ⟨hsn.1, ?_⟩, hsn.2⟩
    rw [← artin_galois_eq_lem_7136]
    exact hW.2.1 _ (hs.2.2 γ)
  refine ⟨γ, ζ, ⟨hζ, h_mem_hyp_506, core_arithmetic_eq_lem_7230.mono fun s hs => hs.2.2.2.1⟩, prop_fld_972, ?_⟩
  exact core_arithmetic_ne_of_cont_lem witt_subspace_eq_of_mvpoly_poly_lem_350 hW (hT.1 γ).2.2 core_arithmetic_eq_lem_7230 (h_frequently_hyp_2.mono fun s hs => hs.2.symm)

end Arithmetic2.MilnorWood.WittSubspaceNs138
