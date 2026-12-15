import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428SumEq434
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem complex_analytic_eq_lem_846 : IsMatrixLinearEqPred1738 := by
  intro n1 polynomial_rings_le_lem_1756 val_fld_2420 val_fld_6470 val_fld_2770 val_fld_6070 mvpoly_poly_eq_lem_1986 val_fld_4210 val_fld_5112 h_step_hyp_21946 germ atlas fin g
  classical
  obtain ⟨M₀, prop_fld_1538, h_step_hyp_24042⟩ := atlas g
  refine ⟨M₀, prop_fld_1538, fun M hM hd r T c₀ ⟨artin_galois_prop_lem_1672, hs⟩ ⟨t1, core_arithmetic_eq_lem_1284, coeff_ne_zero_of_val_lem⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := h_step_hyp_24042 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (mvpolyPolySuppDef_10 (T t)) = T t := fun t ht => matrix_eq_lem_2478 (hs t ht).1
  set α : ℂ → complexAnalyticDef_90 (g + r) := fun t => mvpolyPolySuppDef_10 (T t) with hα
  have h_step_hyp_16344 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ absDef_574 g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (artin_galois_prop_lem_1672 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (h_step_hyp_16344 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : ComplexAnalyticNs122 Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : Full Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.core_arithmetic_prop_of_prime_lem_8, Y.full.mvpolyPolySuppDef_10⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := polynomial_rings_le_lem_1756 _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h core_arithmetic_eq_lem_1284
    exact coeff_ne_zero_of_val_lem (by rw [← hsym _ core_arithmetic_eq_lem_1284, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := val_fld_2420 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := val_fld_6470 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, diff_det_eq_of_matrix_lem_6, matrix_linear_le_lem_796, h_step_hyp_18406, h_step_hyp_23160⟩ := val_fld_6070 _ _ s t Y.U _ C α ρ a X
  have core_arithmetic_eq_lem_23628 := val_fld_2770 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, hsum, h_lin_indep_hyp_32, hmem⟩ := mvpoly_poly_eq_lem_1986 _ _ X.c a X.Δ X.D X.abs_ne_zero_of_mvpoly_poly_lem_22 hcan diff_det_eq_of_matrix_lem_6 matrix_linear_le_lem_796 h_step_hyp_18406
  have hw0 : a core_arithmetic_eq_lem_20322 ∈ X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a core_arithmetic_eq_lem_20322), w ∈ X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, u ∈ X.Δ := X.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu2
  have hG : C.G = C.IsPrimeAbsMemPred := funext fun v => by simp [ComplexAnalyticNs122.G, hF.all.2]
  have hc : (fun w => 1 * X.artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : IsAnalyticMatrixMatrixEqPred ℂ X.artinGaloisDef_1108 {a core_arithmetic_eq_lem_20322} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.convexMeasureDef_704 i j _ hw0
  have core_arithmetic_eq_lem_15176 : ∀ i : t, ev (sym (α core_arithmetic_eq_lem_20322)) (artinGaloisDef_26 X.c (.inr i) (a core_arithmetic_eq_lem_20322)) = 0 := fun i => by
    have hz := (core_arithmetic_eq_lem_23628 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_step_hyp_23160 _ hw0 _ hz.2, ← (X.val core_arithmetic_eq_lem_20322 hu2).1]
    exact val_fld_4210 _ _ X.artinGaloisDef_1108 X.σ _ _ hg0 (X.analytic_fld_4 _ hw0) (hD.mono fun w hw => (core_arithmetic_eq_lem_23628 w hw).2.1) (X.matrix_linear_eventually_lem_18 _ hw0).2.1 hz.1
  obtain ⟨E, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := val_fld_5112 _ s t (sym (α core_arithmetic_eq_lem_20322)) (fun i => artinGaloisDef_26 X.c i (a core_arithmetic_eq_lem_20322))
    (fun i => deriv (fun t => a t i) core_arithmetic_eq_lem_20322) core_arithmetic_eq_lem_15176 hsum (X.polynomial_rings_eq_lem_5700 core_arithmetic_eq_lem_20322 hu2)
  have hdn : LinearRecurrenceNs12 X.c (a core_arithmetic_eq_lem_20322) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ det_exists_lem_30
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have core_arithmetic_prop_lem_2528 := (X.abs_ne_zero_of_mvpoly_poly_lem_22.matrix_linear_eq_lem_6810 core_arithmetic_eq_lem_20322 hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, core_arithmetic_prop_lem_2528.eventually det_exists_lem_30, core_arithmetic_prop_lem_2528.eventually hψ.eventually_analyticAt] with u hu hk h_integrable_hyp_66
      have hau := (X.abs_ne_zero_of_mvpoly_poly_lem_22.matrix_linear_eq_lem_6810 u hu).differentiableAt
      refine ⟨h_integrable_hyp_66.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u h_integrable_hyp_66.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← deriv_eq_of_diff_matrix_lem_4 (fun i j => (hcan i j _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu)).differentiableAt) hau,
        complex_analytic_eq_of_matrix_lem_34 (Filter.mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu) matrix_linear_le_lem_796), matrix_eq_zero_lem_218]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, ψ (a u) - ψ (a core_arithmetic_eq_lem_20322) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a core_arithmetic_eq_lem_20322) ε) (fun w => ψ w - ψ (a core_arithmetic_eq_lem_20322)) a core_arithmetic_eq_lem_20322 isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a core_arithmetic_eq_lem_20322)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [zmodDef_250, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.abs_ne_zero_of_mvpoly_poly_lem_22.ind core_arithmetic_eq_lem_20322 hu2) ((core_arithmetic_prop_lem_2528.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have IsTensorLiouvillePropPred10 := fin g r _ _ Y.U _ C X.Q X.D (a core_arithmetic_eq_lem_20322) X.s X.artinGaloisDef_1108 1 Y.mu hF
    ⟨⟨X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956, X.abs_ne_zero_of_mvpoly_poly_lem_22.conv, hw0⟩, ⟨X.card_ne_zero_of_mvpoly_poly_lem, X.convexMeasureDef_704⟩, fun w hw => ⟨⟨(X.mvpoly_poly_exists_lem_76 w hw).1, C.sub (X.matrix_linear_eventually_lem_18 w hw).1, fun j => by
      have := (X.mvpoly_poly_exists_lem_76 w hw).2 j
      rw [← (core_arithmetic_eq_lem_23628 w hw).1] at this
      exact this⟩, (X.matrix_linear_eventually_lem_18 w hw).2.1⟩, by rw [Matrix.one_mul, X.val_prod_le_lem core_arithmetic_eq_lem_20322 hu2, ← hG]; exact (X.val core_arithmetic_eq_lem_20322 hu2).2.2⟩
  simp only [hc] at IsTensorLiouvillePropPred10
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, h_step_hyp_7254, h_finrank_le_hyp_74⟩ := IsTensorLiouvillePropPred10 hdn h_lin_indep_hyp_32 hmem
  rw [X.val_prod_le_lem core_arithmetic_eq_lem_20322 hu2] at h_finrank_le_hyp_74
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : WittSubspaceNs134 (g + r) (s ⊕ t) (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, h_step_hyp_7254 _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu), congrArg sym (X.val_prod_le_lem u hu)⟩
  obtain ⟨h_step_hyp_32212, hsub, -⟩ := hn.matrix_linear_prop_lem_2132 _ (hB core_arithmetic_eq_lem_20322 hu2)
  have g1 := (germ g r 𝔩 (sym (α core_arithmetic_eq_lem_20322))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analytic_fld_2
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) core_arithmetic_eq_lem_20322 (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α core_arithmetic_eq_lem_20322))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han h_step_hyp_16344 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (h_step_hyp_21946 g r 𝔩 _ h_step_hyp_32212).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  refine ⟨𝔩, linear_recurrence_eq_lem_486, fun u hu => by rw [linear_recurrence_eq_lem_500, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have h_inj_hyp_40 : IsMvpolyPolyEventuallyPred6 0 fun u (i : s) => Sum.elim (α u) (fun p => F.linear_recurrence_le_lem (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.linear_recurrence_le_lem (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := card_le_lem_864 s _ h_inj_hyp_40 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_lem_864 s _ h_inj_hyp_40 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := h_finrank_le_hyp_74 E matrix_linear_eq_of_mvpoly_poly_lem_12
  rw [Fintype.card_coe] at hE
  omega

theorem complex_analytic_iff_lem_4 {g r M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} {x : tensorLiouvilleDef_74 g r M → ℂ} (h : MatrixLinearNs2764 𝒯 x) :
    ∃ 𝒰 : Finset (tensorLiouvilleDef_74 g r M), ContainsSpecialLinear 𝒯 𝒰 ∧ ∀ k, k ∈ 𝒰 ↔ x k ≠ 0 := by
  classical
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  refine ⟨Finset.univ.filter fun k => x k ≠ 0, ⟨⟨T, hT, fun c hc => ?_⟩, fun o => (h2 o).imp fun c hc => ?_⟩,
    fun k => by simp⟩
  · simpa using Finset.prod_ne_zero_iff.1 h1 c hc
  · simpa using hc

theorem complex_analytic_prop_of_prod_lem {g r M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} {𝒰 : Finset (tensorLiouvilleDef_74 g r M)} (h : ContainsSpecialLinear 𝒯 𝒰)
    {x : tensorLiouvilleDef_74 g r M → ℂ} (hx : ∏ k ∈ 𝒰, x k ≠ 0) : MatrixLinearNs2764 𝒯 x := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  rw [Finset.prod_ne_zero_iff] at hx
  exact ⟨⟨T, hT, Finset.prod_ne_zero_iff.2 fun c hc => hx _ (h1 c hc)⟩, fun o => (h2 o).imp fun c hc => hx _ hc⟩

theorem complex_analytic_eq_lem_554 : IsMatrixLinearEqPred1780 := by
  intro good h_step_hyp_42168 coreArithmeticDef_2492 cl complex_analytic_mem_lem_50 linear_recurrence_iff_lem_14 matrix_linear_le_lem_562 root abs_le_lem_1374 h_step_hyp_61652 least g
  obtain ⟨M₀, prop_fld_1538, h_step_hyp_24042⟩ := good g
  refine ⟨M₀, prop_fld_1538, fun M hM hd r W hW => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_step_hyp_24042 M hM hd
  have hB := coreArithmeticDef_2492 g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ absDef_574 g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, val_fld_5822⟩ := hW.2.1
  obtain ⟨𝒰, h_eq_hyp_6070, h𝒰⟩ := complex_analytic_iff_lem_4 (hB.off T1 (hWs _ val_fld_5822))
  obtain ⟨c₀, hc₀⟩ := h_eq_hyp_6070.2 none
  obtain ⟨U, ⟨hΓ, h_step_hyp_61992, hx⟩, hU, -⟩ := (matrix_linear_le_lem_562 g r M c 𝒯 hG).2 𝒰 h_eq_hyp_6070 _ hc₀
  obtain ⟨hhom, hprime⟩ := linear_recurrence_iff_lem_14 _ _ (absDef_574 g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, h_step_hyp_14842⟩ := (h_step_hyp_42168 g r).2.1
  obtain ⟨P, hP, IsConvexMeasureExistsPred82, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (h_step_hyp_14842 T1 (hWs _ val_fld_5822)).1).2.2.2 x (complex_analytic_prop_of_prod_lem h_eq_hyp_6070 hx0)
    rw [(h_step_hyp_14842 T1 (hWs _ val_fld_5822)).2.1] at this
    exact this hrel) W hW ⟨T1, val_fld_5822, hWs _ val_fld_5822, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_mem_hyp_3800 : ∀ T ∈ absProdDef (absDef_574 g r) (co M) 𝒰, mvpolyPolySuppDef_10 T ∈ U.Ω ∧ U.x (mvpolyPolySuppDef_10 T) = cardProdDef (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [h_step_hyp_61992, hx, Set.mem_preimage]
    simp only [matrix_eq_lem_2478 h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, h_step_hyp_22042⟩ := abs_le_lem_1374 _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := IsConvexMeasureExistsPred82 hz
    exact ⟨_, (h_mem_hyp_3800 T hT).1, (h_mem_hyp_3800 T hT).2⟩
  have h_subset_hyp_100 : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ absProdDef (absDef_574 g r) (co M) 𝒰 := fun p hp => by
    have := h_subset_hyp_100 p hp
    rwa [h_step_hyp_61992] at this
  have hxp : ∀ v, U.x v = cardProdDef (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := h_step_hyp_61652 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.prop_fld_1120 γ (hle hγ)).1,
    fun p hp => hU.mem _ (h_subset_hyp_100 p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, h_step_hyp_7622⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_step_hyp_7622
  have h_mem_hyp_3230 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.matrix_linear_prop_lem_2132 T hT).1, (hn.matrix_linear_prop_lem_2132 T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_hyp_3230 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_hyp_3230 p hp, (h_step_hyp_7622 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_step_hyp_7622 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_step_hyp_22042 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (h_subset_hyp_100 p hp) _ (h_mem_hyp_3800 T h3).1 (hpx.trans (h_mem_hyp_3800 T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((complex_analytic_mem_lem_50 _ _).2 γ (U.schemes_curves_eq_lem_3268 γ hγ _ (h_subset_hyp_100 p hp))).2.1, ← hh, matrix_eq_lem_2478 (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.schemes_curves_eq_lem_248 _ (h1 j)).2.1⟩, h2⟩

end OptimalSubvarieties.MatrixLinearNs1428
