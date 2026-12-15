import Proofs.ComplexAnalytic.ComplexAnalyticNs6AbsEq1334
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.LMvpolyPolyCoeff
set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open MatrixLinearNs2372 (ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142)
variable {D : PolynomialRingsNs280} {M : ℕ}

theorem coreArithmeticDef_100 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (h : MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯) {y : A} (hy : y ∈ X) {c₀ : κ}
    (h0 : θ y c₀ ≠ 0) : ∃ T ∈ 𝒯, ∃ 𝒰 : Finset κ, T ⊆ 𝒰 ∧ c₀ ∈ 𝒰 ∧ y ∈ absProdDef X θ 𝒰 := by
  classical
  obtain ⟨T, hT, n⟩ := h.polynomial_rings_prop_of_mvpoly_poly_lem_412 y hy
  exact ⟨T, hT, insert c₀ T, Finset.subset_insert _ _, Finset.mem_insert_self _ _, hy, Finset.prod_ne_zero_iff.2 fun k hk =>
    (Finset.mem_insert.1 hk).elim (fun e => e ▸ h0) (Finset.prod_ne_zero_iff.1 n k)⟩

theorem complex_analytic_eq_lem_408 (n1 : WittSubspaceWeightNs10) (t1 : MatrixLinearNs2372.MvpolyPolyStruct106) : IsMatrixLinearEqPred1688 := by
  intro norm_exists_lem_134 polynomial_rings_le_lem_1756 val_fld_2420 val_fld_6470 core mon top det_prop_of_matrix_card_lem_6 ub conn D M κ _ θ 𝒯 hM h3 hB y c₀ abs_ne_zero_of_mvpoly_poly_lem_22 h0
  classical
  obtain ⟨c, hc⟩ := norm_exists_lem_134 D
  obtain ⟨a₀, ρ₀, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := hc M
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have norm_exists_lem_166 := fun t ht => c.bij.2 _ (abs_ne_zero_of_mvpoly_poly_lem_22.2.1 t ht)
  obtain ⟨A, hA⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have lin : ∀ t ∈ ball (0 : ℂ) 1, ∀ p, c.cd (y t) p = ∑ i, LinearMap.toMatrix' A p i * D.co D.y₀ (y t) i := fun t ht p =>
    (congrFun (LinearMap.congr_fun hA _) p).symm.trans (by
      rw [← (norm_exists_lem_166 t ht).2.2]; exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p)
  have artin_galois_prop_lem_1672 : MatrixLinearNs2372.ComplexAnalyticNs154 fun t => c.cd (y t) := fun p =>
    (DifferentiableOn.fun_sum fun i _ => (abs_ne_zero_of_mvpoly_poly_lem_22.1 i).const_mul _).congr fun t ht => lin t ht p
  have han : AnalyticOnNhd ℂ (fun t => c.cd (y t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (artin_galois_prop_lem_1672 p).analyticOnNhd isOpen_ball t ht
  obtain ⟨T, hT, 𝒰, s1, s2, witt_subspace_eq_lem_2272⟩ := coreArithmeticDef_100 hB.model (abs_ne_zero_of_mvpoly_poly_lem_22.2.1 0 hz) (h0 0 hz)
  obtain ⟨U, -, h_step_hyp_61992, hx, -, -, zc, im⟩ := ub D c M a₀ ρ₀ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  have m0 : c.cd (y 0) ∈ U.Ω := h_step_hyp_61992 ▸ ⟨(norm_exists_lem_166 0 hz).1, by rwa [Set.mem_preimage, (norm_exists_lem_166 0 hz).2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, m0⟩
  obtain ⟨f, hf⟩ := im _ m0
  obtain ⟨C, polynomialRingsDef_244⟩ := conn D c M a₀ ρ₀ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ 𝒯 U P c₀ f hM h3 hB hP
    (fun v core_arithmetic_eq_lem_15176 => ⟨Finset.prod_ne_zero_iff.1 (h_step_hyp_61992.subset core_arithmetic_eq_lem_15176).2.2 _ s2, fun k => by rw [hx]; rfl⟩) _ m0 hf
  obtain ⟨s, t, ρ, a, hP, hind⟩ := polynomial_rings_le_lem_1756 _ _ U (fun t => c.cd (y t)) C (han 0 hz) fun h => by
    obtain ⟨t, ht, n⟩ := abs_ne_zero_of_mvpoly_poly_lem_22.2.2
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht
    exact n ((norm_exists_lem_166 t ht).2.1.symm.trans ((congrArg c.pt this).trans (norm_exists_lem_166 0 hz).2.1))
  have artin_galois_le_lem_2234 : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  replace hP : CoreArithmeticNs228 C _ (min ρ 1) a := ⟨p0, hP.analytic_fld_2.mono artin_galois_le_lem_2234, hP.mem.mono_left artin_galois_le_lem_2234, hP.sum_eq_of_diff_lem.mono artin_galois_le_lem_2234, fun Q h =>
    (n1 _).2 _ a (convex_ball _ _).isPreconnected hP.sum_eq_of_diff_lem hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.prop_fld_2358 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩,
    fun p => (hP.abs_eq_lem_1334 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩,
    fun i j => (hP.prop_fld_2276 i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩⟩
  obtain ⟨R⟩ := val_fld_2420 _ _ s t U _ C _ _ a hP
  obtain ⟨X⟩ := val_fld_6470 _ _ s t U _ C _ _ a hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, polynomial_rings_iff_lem_290, cn, -, sec, -, lie, polynomial_rings_eq_lem_5700, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core _ _ s t U _ C _ _ a hP X
  obtain ⟨V, hV⟩ := mon D c M a₀ ρ₀ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 _ _ _ S Γ polynomial_rings_iff_lem_290 cn
  have mvpoly_poly_eq_lem_1986 : ∀ u ∈ X.Δ, u ∈ ball (0 : ℂ) 1 := fun u h => ball_subset_ball (min_le_right _ _) (X.sub h)
  have hS := fun u (h : u ∈ X.Δ) => (congrArg c.pt (X.val_prod_le_lem u h)).trans (norm_exists_lem_166 u (mvpoly_poly_eq_lem_1986 u h)).2.1
  have finrankDef_12 := (top D c M a₀ ρ₀ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 _ Γ V 𝔥 E _ (norm_exists_lem_166 u (mvpoly_poly_eq_lem_1986 u hu)).1 · hV lie polynomial_rings_eq_lem_5700 matrix_linear_eq_of_mvpoly_poly_lem_12 rfl)
  replace finrankDef_12 := finrankDef_12 ⟨_, (sec _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu)).1, congrArg c.pt (X.val_prod_le_lem u hu)⟩
  obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := hV.matrix_linear_eq_zero_lem_1696 _ ⟨_, (sec _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu)).1, hS u hu⟩
  obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := det_prop_of_matrix_card_lem_6 D V y u abs_ne_zero_of_mvpoly_poly_lem_22 (mvpoly_poly_eq_lem_1986 u hu) linear_recurrence_eq_lem_476.1 (mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu)
    fun w hw => linear_recurrence_eq_lem_486 ⟨_, (sec _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hw)).1, hS w hw⟩)
  refine ⟨V, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844, fun a' b ha hb => ?_⟩
  have h1 := card_le_lem_864 s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((t1 _ _ a' _ _ abs_ne_zero_of_mvpoly_poly_lem_22.1 artin_galois_prop_lem_1672 ha).2 fun p => ⟨Polynomial.X - Polynomial.C (∑ i, MvPolynomial.C (LinearMap.toMatrix' A p i) *
      MvPolynomial.X i), ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t ht => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        lin t ht p]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_self]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_lem_864 s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u h => by
        rw [Sum.elim_inr, polynomialRingsDef_244, hx]
        exact congrArg (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ · (f p)) (norm_exists_lem_166 u h).2.1⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [(norm_exists_lem_166 u (mvpoly_poly_eq_lem_1986 u hu)).2.1, ← linear_recurrence_eq_lem_320] at finrankDef_12
  rw [Fintype.card_coe] at hE
  omega

theorem artin_galois_eq_lem_2490 : IsMatrixLinearEqPred1120 := by
  intro norm_exists_lem_134 finrankDef_12 linear_recurrence_iff_lem_14 val_fld_1970 abs_le_lem_1374 mon ub D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := norm_exists_lem_134 D
  obtain ⟨a, ρ, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨core_arithmetic_le_lem_1694, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne core_arithmetic_le_lem_1694 (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, witt_subspace_eq_lem_2272⟩ := coreArithmeticDef_100 hB.model (hWs _ hy1) h0
  obtain ⟨U, -, h_step_hyp_61992, hx, sep, -⟩ := ub D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := linear_recurrence_iff_lem_14 _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, IsConvexMeasureExistsPred82, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨core_arithmetic_le_lem_1694, hy1, witt_subspace_eq_lem_2272⟩
  have hxp : ∀ v, U.x v = cardProdDef θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have h_mem_hyp_3800 : ∀ y ∈ absProdDef D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = cardProdDef θ c₀ 𝒰 y := fun y h =>
    ⟨h_step_hyp_61992 ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, h_step_hyp_22042⟩ := abs_le_lem_1374 _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := IsConvexMeasureExistsPred82 hz
    exact ⟨_, (h_mem_hyp_3800 y hy).1, (h_mem_hyp_3800 y hy).2⟩
  have hO := fun p hp => h_step_hyp_61992.subset (hS p hp).1.2.1
  have ac := fun (γ : D.core_arithmetic_eq_of_matrix_lem_476 M) p hp => (congrArg c.pt (complex_analytic_eq_lem_334 γ (hO p hp).1)).trans (polynomial_rings_eq_lem_4404.IsConvexMeasureExistsPred2 γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 _ _ _ S Γ hcov hconn
  obtain ⟨Φ, hΦ, h_step_hyp_7622⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_step_hyp_7622
  have h_mem_hyp_3230 : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_, hV.matrix_linear_eq_zero_lem_1696,
    fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_hyp_3230 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_hyp_3230 p hp, (h_step_hyp_7622 _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_step_hyp_7622 _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_step_hyp_22042 _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (h_mem_hyp_3800 y h3).1 (hpx.trans (h_mem_hyp_3800 y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact val_fld_1970 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨((artin_galois_prop_lem_1672 f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl,
        ((artin_galois_prop_lem_1672 f').1 hf' _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl, h hp⟩
  · obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
    have lv : ∀ j, γ j ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := fun j => (h1 j).elim fun δ z => z.2 ▸ δ.2
    refine ⟨m, t, γ, fun j => ⟨lv j, ?_⟩, Matrix.ext_of_mulVec_single fun k => L.matrix_inj_exists_lem D.mem ?_⟩
    · obtain ⟨δ, hδ, e⟩ := h1 j
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.schemes_curves_eq_lem_248 δ hδ p hp, (ac δ p hp).trans (congrArg (arithmeticAction · _) e)⟩
    · rw [L.matrix_linear_eq_lem_4996, h2, sum_mulVec, L.sum_mem_lem_2116]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_mulVec, L.matrix_linear_eq_zero_lem_1314, sub_mulVec, one_mulVec, L.matrix_linear_eq_lem_7996, L.matrix_linear_eq_lem_7176 (WittSubspaceNs1056.combinatorics_graph_le_lem_676 (lv j))]
end PureShimura.ComplexAnalyticNs6
