import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyPolyMatrix235
import Proofs.MvPolynomial.MvpolyPolyMatrix168

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.A
open Matrix Complex aux_sym_6671 aux_sym_6671.L Filter Topology Metric AuxNs6218 Module
open aux_sym_9078 (aux_sym_6975 aux_sym_3628)
open aux_sym_9078.aux_sym_5475 (aux_sym_6959 sym aux_sym_1184 matrixDef_329 aux_sym_1133 aux_sym_165 ConvexComplexStruct aux_sym_7206 mvpolyComplexEventuallyDef_8 matrixSubmoduleComplexDef_5 deriv_eq_lem_19 eq_of_nhds_lem_7 eq_zero_of_matrix_lem_41 card_le_of_complex_dist_lem)
open aux_sym_2832.aux_sym_5475 (AuxNs534)
variable {g r L M : ℕ} {B : AuxNs6218 g} {G : AuxNs4042 B r L M}
theorem _root_.AuxNs5269.aux_lem_28795 {aux_sym_6518 : ℕ} (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) (atlas : aux_sym_2832.aux_sym_5475.auxDef_4621 aux_sym_6518) (en : aux_sym_2832.aux_sym_5475.auxDef_11421) (l1 : finrankDef_40) (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_3490 : auxDef_4440) (aux_sym_2543 : complexOptionDef_7) : AuxNs5269.complexDistDef_27 aux_sym_6518 := by
  classical
  intro g
  refine fun M ⟨hM, hd⟩ h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨h_step_52617, m₁⟩, h_step_2741, m₂, t₁, ht₁, ne⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, aux_sym_5928⟩ := atlas g M ⟨hM, hd⟩ r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have aux_sym_4960 : ∀ t ∈ ball (0 : ℂ) 1, sym (aux_sym_1184 (z t).1) = (z t).1 := fun t ht => aux_sym_9078.aux_sym_5475.aux_eq_lem_13595 (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := aux_sym_5928 (aux_sym_1184 (z 0).1) ((congrArg (· ∈ aux_sym_2832.aux_sym_10858 g r) (aux_sym_4960 0 hz)).mpr (m₁ 0 hz))
    ((aux_sym_4960 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := aux_sym_2543 g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have aux_sym_8152 := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → aux_sym_298.complexDef_360 G.aux_sym_3431 := fun t => Sum.elim (aux_sym_1184 (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.aux_sym_283 (α t) = z t := fun t ht => Prod.ext (aux_sym_4960 t ht) (aux_sym_8152 t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((aux_sym_9078.aux_sym_5475.aux_eq_lem_569 _).symm.trans (congrArg (aux_sym_1184 ·.1) e₁))
    ((G.c.bij.1 _ (U.aux_sym_8917 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (aux_decl_368 (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := aux_decl_368 (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, aux_decl_368, Sum.elim_inr, ← (aux_sym_8152 t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have aux_sym_5811 : aux_sym_9078.aux_sym_8435 fun t => aux_decl_368 (z t) := fun p => p.rec h_step_52617 h_step_2741
  have aux_sym_5420 := fun p => (aux_sym_5811 p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (aux_sym_5420 · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := aux_sym_298.aux_lem_7087 _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.aux_sym_283
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have aux_sym_6682 : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, aux_sym_6544, aux_sym_1186⟩ := top a x j en aux_sym_3490 Y (ρ := min ρ 1) ⟨p0, hP.complex_dist_fld_2.mono aux_sym_6682, hP.mem.mono_left aux_sym_6682, hP.aux_sym_5950.mono aux_sym_6682, fun Q h =>
    (aux_sym_298.aux_lem_4231 _).2 _ β (convex_ball _ _).isPreconnected hP.aux_sym_5950 hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.dist_fld_13 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩,
    fun p => (hP.aux_sym_9447 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩,
    fun i j => (hP.dist_fld_12 i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, aux_sym_9071⟩ := aux_sym_2187 g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {aux_sym_179 l (G.aux_sym_283 (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (aux_sym_5420 · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (aux_sym_6544.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (aux_sym_9071 ⟨0, hz, rfl⟩)
  refine ⟨l, aux_sym_5336, fun t ht => aux_sym_5555.ge (aux_sym_9071 ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = aux_sym_9078.F.aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ (G.aux_sym_283 v) k := by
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
  have aux_sym_6283 : mvpolyComplexEventuallyDef_8 0 fun u (i : s) => Sum.elim (α u) (fun p => aux_sym_9078.F.aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := card_le_of_complex_dist_lem s _ aux_sym_6283 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.fld_1842 _ _ a' _ α aux_sym_5811 (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_complex_dist_lem s _ aux_sym_6283 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at aux_sym_1186
  omega
end AuxNs1671.A
end
