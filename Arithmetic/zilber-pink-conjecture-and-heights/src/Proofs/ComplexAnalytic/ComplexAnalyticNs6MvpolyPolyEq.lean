import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

private lemma mvpoly_poly_eq_lem_1132 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ)
    (y : ℂ) : zmodDef_250 P w y = Polynomial.eval₂RingHom (MvPolynomial.eval w) y P := by
  simp [zmodDef_250, Polynomial.eval_map]

private lemma mvpoly_poly_eq_lem_1780 {d1 d2 : Type} (P : Polynomial (MvPolynomial d1 ℂ))
    (w : d1 ⊕ d2 → ℂ) (y : ℂ) :
    zmodDef_250 (P.map (MvPolynomial.rename Sum.inl).toRingHom) w y = zmodDef_250 P (fun i => w (.inl i)) y := by
  simp only [zmodDef_250, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => MvPolynomial.eval_rename _ _ _

private lemma complex_analytic_prop_lem_34 {E d1 d2 : Type} {D : Set E} {a : E → d1 ⊕ d2 → ℂ} {φ : E → ℂ}
    (h : ComplexAnalyticNs22 D (fun w i => a w (.inl i)) φ) : ComplexAnalyticNs22 D a φ := by
  obtain ⟨P, hP, hz⟩ := h
  refine ⟨P.map (MvPolynomial.rename Sum.inl).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 hP
  · rw [mvpoly_poly_eq_lem_1780]
    exact hz w hw

private lemma complex_analytic_eq_zero_of_mvpoly_poly_lem_14 {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (hd : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (h : zmodDef_250 P w y = 0) : zmodDef_250 R w y = 0 := by
  rw [mvpoly_poly_eq_lem_1132] at h ⊢
  have := map_dvd (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) hd
  rw [h, map_pow, zero_dvd_iff] at this
  exact (pow_eq_zero_iff hn.ne').1 this

private lemma complex_analytic_ne_zero_lem_48 {d ι : Type} (Q : ComplexAnalyticNs60 d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h0
  have := Q.lc j
  rw [h0, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

private lemma poly_deriv_ne_zero_of_mvpoly_lem_10 {d ι : Type} (Q : ComplexAnalyticNs60 d ι) (j : ι) {w : d → ℂ} {y : ℂ}
    (hw : MvPolynomial.eval w Q.h ≠ 0) (hy : zmodDef_250 (Q.P j) w y = 0) :
    zmodDef_250 (Polynomial.derivative (Q.P j)) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Q.sep j
  intro h0
  apply hw
  rw [mvpoly_poly_eq_lem_1132] at hy h0
  have := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) huv
  rw [map_add, map_mul, map_mul, hy, h0, mul_zero, mul_zero, add_zero] at this
  simpa using this.symm

private def ComplexAnalyticNs60.comp {d ι κ : Type} (Q : ComplexAnalyticNs60 d ι) (f : κ → ι) : ComplexAnalyticNs60 d κ where
  P j := Q.P (f j)
  h := Q.h
  ne := Q.ne
  lc j := Q.lc (f j)
  sep j := Q.sep (f j)

private lemma mvpoly_poly_deriv_exists_lem_12 {d : Type} [Fintype d] {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℂ → d → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 ρ)) (hG : ∀ u ∈ ball (0 : ℂ) ρ, IsMvpolyPolyEventuallyPred6 u a)
    {h : MvPolynomial d ℂ} (hh : h ≠ 0) (i0 : d) :
    ∃ u1 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a u1) h ≠ 0 ∧ deriv (fun t => a t i0) u1 ≠ 0 := by
  obtain ⟨matrixLinearDef_96, hua, h_lt_hyp_1910⟩ : ∃ matrixLinearDef_96 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a matrixLinearDef_96) h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (hG 0 (mem_ball_self hρ) h (Filter.mem_of_superset (ball_mem_nhds 0 hρ) hc))
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (a u) h) matrixLinearDef_96 :=
    (MvPolynomial.continuous_eval h).continuousAt.comp (ha matrixLinearDef_96 hua).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_ne h_lt_hyp_1910).and (isOpen_ball.mem_nhds hua))
  by_contra hc
  push Not at hc
  have hconst : ∀ u ∈ ball matrixLinearDef_96 r, a u i0 = a matrixLinearDef_96 i0 := fun u hu =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball matrixLinearDef_96 r).isPreconnected
      (fun v core_arithmetic_eq_lem_15176 => ((analyticAt_pi_iff.1 (ha v (hball v core_arithmetic_eq_lem_15176).2)) i0).differentiableAt.differentiableWithinAt)
      (fun v core_arithmetic_eq_lem_15176 => hc v (hball v core_arithmetic_eq_lem_15176).2 (hball v core_arithmetic_eq_lem_15176).1) hu (mem_ball_self hr)
  have h0 := hG matrixLinearDef_96 hua (MvPolynomial.X i0 - MvPolynomial.C (a matrixLinearDef_96 i0)) (by
    filter_upwards [ball_mem_nhds matrixLinearDef_96 hr] with u hu
    simp [hconst u hu])
  have h1 := congrArg (MvPolynomial.eval fun _ => a matrixLinearDef_96 i0 + 1) h0
  simp at h1

theorem complex_analytic_eq_lem_738 : IsComplexAnalyticEqPred258 := by
  intro val_fld_5594 hN1 val_fld_5486 g m d1 d2 _ _ _ U v1 C α ρ a hP
  let φ : complexAnalyticDef_106 g ⊕ (m ⊕ PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) → ℂ → ℂ := fun j u =>
    Sum.elim (α u) (Sum.elim (U.x (α u)) fun e => C.G (α u) e.1 e.2) j
  have halg : ∀ j, ComplexAnalyticNs22 (ball 0 ρ) a (φ j) := by
    rintro (p | j | e)
    · exact complex_analytic_prop_lem_34 (hP.prop_fld_2358 p)
    · exact complex_analytic_prop_lem_34 (hP.abs_eq_lem_1334 j)
    · exact hP.prop_fld_2276 e.1 e.2
  choose P hP0 hPz using halg
  obtain ⟨Q, hQ⟩ := val_fld_5486 (d1 ⊕ d2) (complexAnalyticDef_106 g ⊕ (m ⊕ PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)) P hP0
  choose n hn hdvd using hQ
  have hQz : ∀ j, ∀ u ∈ ball (0 : ℂ) ρ, zmodDef_250 (Q.P j) (a u) (φ j u) = 0 := fun j u hu =>
    complex_analytic_eq_zero_of_mvpoly_poly_lem_14 (hn j) (hdvd j) (hPz j u hu)
  have hG : ∀ u ∈ ball (0 : ℂ) ρ, IsMvpolyPolyEventuallyPred6 u a :=
    (hN1 (d1 ⊕ d2)).2 _ a (convex_ball 0 ρ).isPreconnected hP.sum_eq_of_diff_lem hP.ind
  obtain ⟨i0⟩ := hP.ne
  obtain ⟨u1, hu1, h_step_hyp_26740, core_arithmetic_eq_lem_3242⟩ :=
    mvpoly_poly_deriv_exists_lem_12 hP.pos hP.sum_eq_of_diff_lem hG Q.ne (.inl i0)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ j, ∃ y : (d1 ⊕ d2 → ℂ) → ℂ, AnalyticAt ℂ y (a u1) ∧ y (a u1) = φ j u1 ∧
      (∀ᶠ w in 𝓝 (a u1), zmodDef_250 (Q.P j) w (y w) = 0) ∧
      ∀ᶠ q in 𝓝 (a u1, φ j u1), zmodDef_250 (Q.P j) q.1 q.2 = 0 → q.2 = y q.1 := fun j =>
    val_fld_5594 (d1 ⊕ d2) (Q.P j) (a u1) (φ j u1) (hQz j u1 hu1)
      (poly_deriv_ne_zero_of_mvpoly_lem_10 Q j h_step_hyp_26740 (hQz j u1 hu1))
  choose y h_step_hyp_53366 _ hyz h_step_hyp_306 using witt_subspace_prop_of_mvpoly_poly_lem_138
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 (a u1), MvPolynomial.eval w Q.h ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (y j) w ∧ zmodDef_250 (Q.P j) w (y j w) = 0 :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h_step_hyp_26740).and
      (Filter.eventually_all.2 fun j => (h_step_hyp_53366 j).eventually_analyticAt.and (hyz j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have hφc : ∀ j, ContinuousAt (φ j) u1 := by
    have h_cont_hyp_258 : ContinuousAt α u1 := (hP.analytic_fld_2 u1 hu1).continuousAt
    have hW : α u1 ∈ C.W := hP.mem hu1
    rintro (p | j | e)
    · exact (continuous_apply p).continuousAt.comp h_cont_hyp_258
    · exact ((analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 _ (C.sub hW))) j).continuousAt.comp h_cont_hyp_258
    · have h_cont_hyp_150 : ContinuousAt (fun v => C.G v e.1 e.2) (α u1) := by
        simp only [ComplexAnalyticNs122.G, Matrix.smul_apply, smul_eq_mul]
        exact ((C.analytic_fld_6 _ hW).continuousAt.inv₀ (C.ne _ hW).1).mul
          (C.val_fld_4678 e.1 e.2 _ (C.sub hW)).continuousAt
      exact h_cont_hyp_150.comp h_cont_hyp_258
  have zmodDef_48 : ∀ j, ∀ᶠ u in 𝓝 u1, φ j u = y j (a u) := by
    intro j
    have ht : Tendsto (fun u => (a u, φ j u)) (𝓝 u1) (𝓝 (a u1, φ j u1)) :=
      ((hP.sum_eq_of_diff_lem u1 hu1).continuousAt.prodMk (hφc j)).tendsto
    filter_upwards [ht.eventually (h_step_hyp_306 j), isOpen_ball.mem_nhds hu1] with u hu hu'
    exact hu (hQz j u hu')
  have hderiv : ContinuousAt (deriv fun t => a t (.inl i0)) u1 :=
    ((analyticAt_pi_iff.1 (hP.sum_eq_of_diff_lem u1 hu1)) (.inl i0)).deriv.continuousAt
  have hΔ : ∀ᶠ u in 𝓝 u1, u ∈ ball (0 : ℂ) ρ ∧ a u ∈ ball (a u1) ε ∧
      deriv (fun t => a t (.inl i0)) u ≠ 0 ∧ ∀ j, φ j u = y j (a u) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hu1)
      (((hP.sum_eq_of_diff_lem u1 hu1).continuousAt.tendsto.eventually_mem (ball_mem_nhds _ hε)).and
        ((hderiv.eventually_ne core_arithmetic_eq_lem_3242).and (Filter.eventually_all.2 zmodDef_48)))
  obtain ⟨δ, hδ, h_step_hyp_21628⟩ := Metric.eventually_nhds_iff_ball.1 hΔ
  refine ⟨{
    Δ := ball u1 δ
    D := ball (a u1) ε
    Q := ComplexAnalyticNs60.comp Q Sum.inr
    σ := fun w p => y (.inl p) w
    ξ := fun w j => y (.inr (.inl j)) w
    artinGaloisDef_1108 := fun w => Matrix.of fun i k => y (.inr (.inr (i, k))) w
    abs_ne_zero_of_mvpoly_poly_lem_22 :=
      { val_fld_3956 := isOpen_ball
        conv := convex_ball _ _
        isOpen := isOpen_ball
        ne := ⟨u1, mem_ball_self hδ⟩
        matrix_linear_eq_lem_6810 := fun u hu => hP.sum_eq_of_diff_lem u (h_step_hyp_21628 u hu).1
        maps := fun u hu => (h_step_hyp_21628 u hu).2.1
        ind := fun u hu => hG u (h_step_hyp_21628 u hu).1 }
    sub := fun u hu => (h_step_hyp_21628 u hu).1
    polynomial_rings_eq_lem_5700 := fun u hu => ⟨i0, (h_step_hyp_21628 u hu).2.2.1⟩
    analytic_fld_4 := fun w hw => analyticAt_pi_iff.2 fun p => ((hball w hw).2 (.inl p)).1
    analytic_fld := fun w hw => analyticAt_pi_iff.2 fun j => ((hball w hw).2 (.inr (.inl j))).1
    convexMeasureDef_704 := fun i k w hw => ((hball w hw).2 (.inr (.inr (i, k)))).1
    prop_fld_968 := fun p => ⟨Q.P (.inl p), complex_analytic_ne_zero_lem_48 Q _, fun w hw => ((hball w hw).2 (.inl p)).2⟩
    mvpoly_poly_exists_lem_76 := fun w hw => ⟨(hball w hw).1, ?_⟩
    val := fun u hu => ?_ }⟩
  · rintro (j | e)
    · exact ((hball w hw).2 (.inr (.inl j))).2
    · exact ((hball w hw).2 (.inr (.inr e))).2
  · have h := (h_step_hyp_21628 u hu).2.2.2
    refine ⟨funext fun p => (h (.inl p)).symm, funext fun j => (h (.inr (.inl j))).symm, ?_⟩
    ext i k
    exact (h (.inr (.inr (i, k)))).symm

end PureShimura.ComplexAnalyticNs6
