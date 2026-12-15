import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.ComplexAnalytic.ASchemesCurvesEq
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixExistsPred76

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura PureShimura.L Filter Topology Metric CoreArithmeticNs3622 Module
open MatrixLinearNs2372 (artinGaloisDef_1040 ArtinGaloisNs1088)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106 sym mvpolyPolySuppDef_10 IsAnalyticMatrixMatrixEqPred convexMeasureDef_96 artinGaloisDef_26 AnalyticConvexStruct zmodDef_250 IsMvpolyPolyEventuallyPred6 IsSubmoduleMatrixMemPred deriv_eq_of_diff_matrix_lem_4 complex_analytic_eq_of_matrix_lem_34 matrix_eq_zero_lem_218 card_le_lem_864)
open OptimalSubvarieties.MatrixLinearNs1428 (LinearRecurrenceNs12)
variable {g r L M : ℕ} {B : CoreArithmeticNs3622 g} {G : PolynomialRingsNs1390 B r L M}
theorem _root_.WittSubspaceNs918.complex_analytic_eq_lem_888 {inf_place_fld_8 : ℕ} (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) (atlas : OptimalSubvarieties.MatrixLinearNs1428.IsMatrixExistsPred76 inf_place_fld_8) (en : OptimalSubvarieties.MatrixLinearNs1428.IsPolynomialRingsEqPred1350) (l1 : IsFinrankIffPred4) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (core_arithmetic_le_lem_2090 : IsComplexAnalyticIffPred4) (complex_analytic_eq_lem_214 : IsWittSubspaceExistsPred196) : WittSubspaceNs918.IsArtinGaloisExistsPred542 inf_place_fld_8 := by
  classical
  intro g
  refine fun M ⟨hM, hd⟩ h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨h_step_hyp_59470, m₁⟩, h_step_hyp_3168, m₂, t₁, ht₁, ne⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, polynomial_rings_iff_lem_290⟩ := atlas g M ⟨hM, hd⟩ r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have IsMatrixSumEqPred2 : ∀ t ∈ ball (0 : ℂ) 1, sym (mvpolyPolySuppDef_10 (z t).1) = (z t).1 := fun t ht => MatrixLinearNs2372.MatrixLinearNs1428.matrix_eq_lem_2478 (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := polynomial_rings_iff_lem_290 (mvpolyPolySuppDef_10 (z 0).1) ((congrArg (· ∈ OptimalSubvarieties.absDef_574 g r) (IsMatrixSumEqPred2 0 hz)).mpr (m₁ 0 hz))
    ((IsMatrixSumEqPred2 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := complex_analytic_eq_lem_214 g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have norm_exists_lem_166 := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 := fun t => Sum.elim (mvpolyPolySuppDef_10 (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.IsConvexMeasureExistsPred2 (α t) = z t := fun t ht => Prod.ext (IsMatrixSumEqPred2 t ht) (norm_exists_lem_166 t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_eq_lem_766 _).symm.trans (congrArg (mvpolyPolySuppDef_10 ·.1) e₁))
    ((G.c.bij.1 _ (U.schemes_curves_eq_lem_3268 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (diff_deriv_eq_lem (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := diff_deriv_eq_lem (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, diff_deriv_eq_lem, Sum.elim_inr, ← (norm_exists_lem_166 t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have artin_galois_prop_lem_1672 : MatrixLinearNs2372.ComplexAnalyticNs154 fun t => diff_deriv_eq_lem (z t) := fun p => p.rec h_step_hyp_59470 h_step_hyp_3168
  have matrix_linear_eq_lem_6810 := fun p => (artin_galois_prop_lem_1672 p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (matrix_linear_eq_lem_6810 · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := ComplexAnalyticNs6.core_arithmetic_eq_lem_5478 _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.IsConvexMeasureExistsPred2
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have artin_galois_le_lem_2234 : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := top a x j en core_arithmetic_le_lem_2090 Y (ρ := min ρ 1) ⟨p0, hP.analytic_fld_2.mono artin_galois_le_lem_2234, hP.mem.mono_left artin_galois_le_lem_2234, hP.sum_eq_of_diff_lem.mono artin_galois_le_lem_2234, fun Q h =>
    (ComplexAnalyticNs6.core_arithmetic_eq_lem_3234 _).2 _ β (convex_ball _ _).isPreconnected hP.sum_eq_of_diff_lem hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.prop_fld_2358 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩,
    fun p => (hP.abs_eq_lem_1334 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩,
    fun i j => (hP.prop_fld_2276 i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, polynomial_rings_le_lem_1608⟩ := core_arithmetic_le_lem_1308 g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {submoduleAbsDef l (G.IsConvexMeasureExistsPred2 (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (matrix_linear_eq_lem_6810 · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (polynomial_rings_not_lem_24.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (polynomial_rings_le_lem_1608 ⟨0, hz, rfl⟩)
  refine ⟨l, linear_recurrence_eq_lem_486, fun t ht => linear_recurrence_eq_lem_500.ge (polynomial_rings_le_lem_1608 ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = MatrixLinearNs2372.F.linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ (G.IsConvexMeasureExistsPred2 v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have matrix_linear_ne_zero_lem_490 : IsMvpolyPolyEventuallyPred6 0 fun u (i : s) => Sum.elim (α u) (fun p => MatrixLinearNs2372.F.linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := card_le_lem_864 s _ matrix_linear_ne_zero_lem_490 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.val_fld_4174 _ _ a' _ α artin_galois_prop_lem_1672 (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_lem_864 s _ matrix_linear_ne_zero_lem_490 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at convexMeasureDef_106
  omega
end MixedShimura.A
end
