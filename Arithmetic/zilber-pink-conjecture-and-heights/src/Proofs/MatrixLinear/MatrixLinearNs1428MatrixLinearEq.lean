import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_eq_lem_12918 : IsPolynomialRingsEqPred248 := by
  intro c1 val_fld_4870 val_fld_2770 val_fld_6070 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 val_fld_4210 val_fld_5112 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, diff_det_eq_of_matrix_lem_6, matrix_linear_le_lem_796, h_step_hyp_18406, h_step_hyp_23160⟩ := val_fld_6070 g m d1 d2 U v1 C α ρ a X
  have core_arithmetic_eq_lem_23628 := val_fld_2770 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, hsum, h_lin_indep_hyp_32, hmem⟩ := mvpoly_poly_eq_lem_1986 (d1 ⊕ d2) (PolynomialRingsNs1822 g) X.c a X.Δ X.D X.abs_ne_zero_of_mvpoly_poly_lem_22 han diff_det_eq_of_matrix_lem_6 matrix_linear_le_lem_796 h_step_hyp_18406
  have hw0 : a core_arithmetic_eq_lem_20322 ∈ X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a core_arithmetic_eq_lem_20322), w ∈ X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw0
  have h_eq_hyp_7448 := polynomial_rings_eq_lem_4406 (d1 ⊕ d2) (PolynomialRingsNs1822 g) X.c X.D _ X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956 X.abs_ne_zero_of_mvpoly_poly_lem_22.conv han diff_det_eq_of_matrix_lem_6 hmem ⟨a core_arithmetic_eq_lem_20322, hw0, matrix_linear_le_lem_796 core_arithmetic_eq_lem_20322 hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → TensorLiouvilleUltraNs g (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) := fun w => (X.s w, fun e => X.artinGaloisDef_1108 w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.card_ne_zero_of_mvpoly_poly_lem w hw).prod (analyticAt_pi_iff.2 fun e => X.convexMeasureDef_704 e.1 e.2 w hw)
  have h_exists_hyp_20 : ∀ w ∈ X.D, CoreArithmeticOneNs U X.Q w (σ w) := fun w hw =>
    ⟨(X.mvpoly_poly_exists_lem_76 w hw).1, C.sub (X.matrix_linear_eventually_lem_18 w hw).1, fun j => by
      have := (X.mvpoly_poly_exists_lem_76 w hw).2 j
      rw [← (core_arithmetic_eq_lem_23628 w hw).1] at this
      exact this⟩
  have h_coeff_eq_hyp_48 : ∀ w ∈ X.D, (w, σ w) ∈ IsMvpolyPolyAbsEventuallyPred U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw) h_exists_hyp_20⟩
  obtain ⟨Γ, hΓ, hcov⟩ := val_fld_4870 g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a core_arithmetic_eq_lem_20322, σ (a core_arithmetic_eq_lem_20322)) (h_coeff_eq_hyp_48 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U X.Q) (a core_arithmetic_eq_lem_20322, σ (a core_arithmetic_eq_lem_20322)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.abs_ne_zero_of_mvpoly_poly_lem_22.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a core_arithmetic_eq_lem_20322, σ (a core_arithmetic_eq_lem_20322))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_coeff_eq_hyp_48 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have h_step_hyp_61992 : ∀ p ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U X.Q) (a core_arithmetic_eq_lem_20322, σ (a core_arithmetic_eq_lem_20322)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_coeff_eq_hyp_48 _ hw0)
  have hg0 : IsAnalyticMatrixMatrixEqPred ℂ X.artinGaloisDef_1108 {a core_arithmetic_eq_lem_20322} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.convexMeasureDef_704 i j _ hw0
  have core_arithmetic_eq_lem_15176 : ∀ i : d2, ev (sym (α core_arithmetic_eq_lem_20322)) (artinGaloisDef_26 X.c (.inr i) (a core_arithmetic_eq_lem_20322)) = 0 := fun i => by
    have hz := (core_arithmetic_eq_lem_23628 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_step_hyp_23160 _ hw0 _ hz.2, ← (X.val core_arithmetic_eq_lem_20322 hu2).1]
    exact val_fld_4210 g _ X.artinGaloisDef_1108 X.σ _ _ hg0 (X.analytic_fld_4 _ hw0) (hD.mono fun w hw => (core_arithmetic_eq_lem_23628 w hw).2.1) (X.matrix_linear_eventually_lem_18 _ hw0).2.1 hz.1
  obtain ⟨E, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := val_fld_5112 g d1 d2 (sym (α core_arithmetic_eq_lem_20322)) (fun i => artinGaloisDef_26 X.c i (a core_arithmetic_eq_lem_20322))
    (fun i => deriv (fun t => a t i) core_arithmetic_eq_lem_20322) core_arithmetic_eq_lem_15176 hsum (X.polynomial_rings_eq_lem_5700 core_arithmetic_eq_lem_20322 hu2)
  refine ⟨core_arithmetic_eq_lem_20322, hu2, _, Γ, _, E, hΓ, hcov, hconn, h_step_hyp_61992, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, h_lin_indep_hyp_32, ?_, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.artinGaloisDef_1108 (a core_arithmetic_eq_lem_20322) hcov hconn.isPreconnected hΓ h_step_hyp_61992 (X.card_ne_zero_of_mvpoly_poly_lem _ hw0).continuousAt hg0
    (by rw [X.val_prod_le_lem core_arithmetic_eq_lem_20322 hu2]; exact (X.val core_arithmetic_eq_lem_20322 hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.matrix_linear_eventually_lem_18 w hw).1, h_eq_hyp_7448 w hw⟩)

def ConvexMeasureNs2114.matrixLinearDef_480 {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g))
    (h : ∀ p ∈ S, p.2.1 ∈ ArtinGaloisNs2080 g) : ConvexMeasureNs2114 S Γ g where
  pr := id
  π := Γ.subtype
  matrix_linear_eq_lem_6810 := fun p hp => ⟨analyticAt_id, h p hp⟩
  zmod_eq_lem_226 := fun _ _ _ => rfl

theorem matrix_linear_eq_lem_2130 : polynomial_rings_eq_lem_1360 := by
  intro mvpolyPolyDef_950 core mon val_fld_2452 val_fld_6094 a3 val_fld_5562 t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, S, Γ, 𝔥, E, -, hcov, hconn, h_step_hyp_61992, hgr, -, h_lin_indep_hyp_32, h_exists_hyp_124, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (ConvexMeasureNs2114.matrixLinearDef_480 S Γ fun p hp => hU (h_step_hyp_61992 p hp))
  have core_arithmetic_prop_lem_2620 : ∀ u ∈ X.Δ, α u ∈ (fun p : WittSubspaceNs134 g (d1 ⊕ d2) (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) =>
      (ConvexMeasureNs2114.matrixLinearDef_480 S Γ fun p hp => hU (h_step_hyp_61992 p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu)).1, X.val_prod_le_lem u hu⟩
  have hH : sym (α core_arithmetic_eq_lem_20322) ∈ absDef_314 g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨core_arithmetic_eq_lem_20322, X.sub hu2, 𝔫, hn.sp, hn.normal _ (core_arithmetic_prop_lem_2620 _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (core_arithmetic_prop_lem_2620 u hu) _ (core_arithmetic_prop_lem_2620 _ hu2)
  · have hr : (ConvexMeasureNs2114.matrixLinearDef_480 S Γ fun p hp => hU (h_step_hyp_61992 p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (AbelianHeightsNs14 g ℚ)) h_lin_indep_hyp_32
      (fun γ hγ b hb => h_exists_hyp_124 γ hγ 𝔥 b h_lin_indep_hyp_32 fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((val_fld_2452 g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322)) _ (mvpolyPolyDef_950 g _ hH).2.1 ((val_fld_6094 g 𝔫).2 hn.sp) (val_fld_6094 g 𝔫).1 (hn.normal _ (core_arithmetic_prop_lem_2620 _ hu2))
    have h4 := val_fld_5562 g _ hH (submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ)) ⊓ pp (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322))) E inf_le_right
      (fun c hc => matrix_linear_eq_of_mvpoly_poly_lem_12 _ (h2 c (h3 hc)))
    omega

theorem matrix_linear_eq_lem_12706 : IsMatrixLinearEqPred908 := by
  intro val_fld_6094 polynomial_rings_le_lem_1756 val_fld_2420 val_fld_6470 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := polynomial_rings_le_lem_1756 g m U α C hα hnc
  obtain ⟨R⟩ := val_fld_2420 g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := val_fld_6470 g m s t U _ C α ρ a hP R
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, 𝔫, mvpoly_poly_submodule_exists_lem_6, h_step_hyp_32212, matrix_linear_eq_of_mvpoly_poly_lem_12, hdim⟩ := matrix_linear_lt_lem_352 g m s t U _ C α ρ a hU hP X
  have h := matrix_linear_le_lem_2088 g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.analytic_fld_2 (fun u hu => hU (C.sub (hP.mem hu)))
    core_arithmetic_eq_lem_20322 hu2 h_step_hyp_32212 (val_fld_6094 g 𝔫).1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, mvpoly_poly_submodule_exists_lem_6, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem matrix_linear_eq_lem_7616 : IsMatrixLinearEqPred402 := by
  intro mvpolyPolyDef_950 prop_fld_68 linear_recurrence_eq_lem_372 val_fld_5704 val_fld_3308 val_fld_2452 g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : WittSubspaceNs134 g d e => X.pr p.2.1) '' S with hT
  let A : Set (AbelianHeightsNs14 g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (IsAbsExistsPred380 v - IsAbsExistsPred380 v').map l}
  obtain ⟨⟨L, hL⟩, schemes_curves_eq_lem_3492⟩ := val_fld_2452 g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (AbelianHeightsNs14 g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(val_fld_3308 g' X.π.range _ l).2 ?_, (val_fld_3308 g' X.π.range _ l).1 (linear_recurrence_eq_lem_372 g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : IsMatrixMatrixEqZeroPred2 (IsAbsExistsPred380 (X.pr q.2.1)) := (mvpolyPolyDef_950 g' _ (X.matrix_linear_eq_lem_6810 q hq).2).2.1.2.1
    have h2 : IsMatrixMatrixEqZeroPred2 (IsAbsExistsPred380 (X.pr q'.2.1)) := (mvpolyPolyDef_950 g' _ (X.matrix_linear_eq_lem_6810 q' hq').2).2.1.2.1
    unfold IsMatrixMatrixEqZeroPred2 at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      IsAbsExistsPred380 v - IsAbsExistsPred380 v' ∈ submoduleDef_216 (LieSubalgebra.lieSpan ℚ (AbelianHeightsNs14 g' ℚ) A : Set (AbelianHeightsNs14 g' ℚ)) := fun v core_arithmetic_eq_lem_15176 v' hv' =>
    (val_fld_5704 g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, core_arithmetic_eq_lem_15176, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (AbelianHeightsNs14 g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, v', hv', l, rfl⟩
    have := (val_fld_5704 g' _ _).1 (hm v core_arithmetic_eq_lem_15176 v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (schemes_curves_eq_lem_3492 c ((hL c).1 (hle hc)).2).1
      have := hk (IsAbsExistsPred380 (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((prop_fld_68 g').2.2 _).2 _ (X.matrix_linear_eq_lem_6810 q hq).2, ← X.zmod_eq_lem_226 δ q hq]
      exact hdiff _ ⟨_, hcov.schemes_curves_eq_lem_248 δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end MatrixLinearNs2372.MatrixLinearNs1428
