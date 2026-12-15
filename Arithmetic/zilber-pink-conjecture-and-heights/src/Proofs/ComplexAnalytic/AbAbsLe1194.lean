import Proofs.PolynomialRings.MatrixLinearNs826Iff160
import Proofs.CoreArithmetic.AbCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.Ab
open Matrix Complex Filter Topology Metric
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) {y : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsMatrixDetPrimeExistsPred2 D}

theorem abs_le_lem_1194 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsPolynomialRingsEqPred1016 := fun D => by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨G, h⟩ := MatrixLinearNs806.Ab.matrix_linear_exists_lem c hc ce CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  rw [c.op.2.2.2.2] at h
  exact ⟨⟨c, G, h⟩⟩

theorem tendsto_eq_lem_348 (h : y ∈ D.X) : Tendsto c.pt (𝓝 (c.cd y)) (𝓝[D.X] y) :=
  let ⟨a, b, _⟩ := c.bij.2 y h
  tendsto_nhdsWithin_iff.2 ⟨(c.matrix_linear_eq_lem_6810.1 _ a).continuousAt.tendsto.mono_right (congrArg 𝓝 b).le,
    (c.op.1.eventually_mem a).mono fun v core_arithmetic_eq_lem_15176 => (c.bij.1 v core_arithmetic_eq_lem_15176).1⟩
theorem poly_iff_lem_26 (h : y ∈ D.X) {p : IsPolynomialRingsEqPred490 D.n ℝ → Prop} : (∀ᶠ x in 𝓝[D.X] y, p x) ↔ ∀ᶠ v in 𝓝 (c.cd y), p (c.pt v) :=
  ⟨fun a => (tendsto_eq_lem_348 c h).eventually a, fun a => (((c.matrix_linear_eq_lem_6810.2 y h).tendsto.eventually a).and self_mem_nhdsWithin).mono
    fun x b => (congrArg p (c.bij.2 x b.2).2.1).mp b.1⟩
theorem complex_analytic_iff_lem_56 (h : y ∈ D.X) : IsMatrixLinearEventuallyPred26 D f y ↔ AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd y) := by
  obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  obtain ⟨a, -, b⟩ := c.bij.2 y h
  exact ⟨fun ⟨φ, p, q⟩ => (p.comp_of_eq (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin _) b).congr
      ((((poly_iff_lem_26 c h).1 q).and (c.op.1.eventually_mem a)).mono fun v e => (e.1.trans (congrArg φ (ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c e.2))).symm),
    fun p => ⟨fun ξ => f (c.pt (F ξ)), p.comp_of_eq (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 F _) (hF y h), eventually_mem_nhdsWithin.mono
      fun x e => congrArg f ((congrArg c.pt (hF x e)).trans (c.bij.2 x e).2.1).symm⟩⟩

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E → ℂ} {v : E} (a : AnalyticAt ℂ F v)
    (b : AnalyticAt ℂ G v) (h : ∀ᶠ w in 𝓝 v, F w * G w = 0) : F =ᶠ[𝓝 v] 0 ∨ G =ᶠ[𝓝 v] 0 := by
  obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.1 (a.eventually_analyticAt.and (b.eventually_analyticAt.and h))
  refine or_iff_not_imp_left.2 fun z => ?_
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ((not_eventually.1 z).and_eventually (ball_mem_nhds v p)).exists
  exact (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun u e => (s e).2.1) (convex_ball v r).isPreconnected complexAnalyticDef_38
    ((((s complexAnalyticDef_38).1.continuousAt.eventually_ne abelianHeightsDef_260).and (isOpen_ball.eventually_mem complexAnalyticDef_38)).mono
      fun u e => (mul_eq_zero.1 (s e.2).2.2).resolve_left e.1)).eventuallyEq_of_mem (ball_mem_nhds v p)

theorem schemes_curves_eq_zero_of_diff_on_diff_lem (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) : IsDiffAnalyticSubmoduleNeZeroPred := fun D f => by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨-, -, -, -, m⟩ := finrankDef_12 D c
  refine ⟨(m f).trans ⟨fun a y h => (complex_analytic_iff_lem_56 c h).2 (a _ (c.bij.2 y h).1), fun a v h =>
      (congrArg _ (c.bij.1 v h).2).mp ((complex_analytic_iff_lem_56 c (c.bij.1 v h).1).1 (a _ (c.bij.1 v h).1))⟩, fun y h a => ?_,
    fun g S o p a y h e x hx => ?_⟩
  · have a := (complex_analytic_iff_lem_56 c h).1 a
    exact ⟨(a.continuousAt.comp_continuousWithinAt (c.matrix_linear_eq_lem_6810.2 y h)).congr (fun x e => congrArg f (c.bij.2 x e).2.1.symm)
        (congrArg f (c.bij.2 y h).2.1.symm),
      (((c.matrix_linear_eq_lem_6810.2 y h).tendsto.eventually a.eventually_analyticAt).and self_mem_nhdsWithin).mono
        fun x e => (complex_analytic_iff_lem_56 c e.2).2 e.1, fun g b e => (matrix_linear_prop_of_mvpoly_poly_lem_2 a ((complex_analytic_iff_lem_56 c h).1 b) ((poly_iff_lem_26 c h).1 e)).imp
          (poly_iff_lem_26 c h (p := fun x => f x = 0)).2 (poly_iff_lem_26 c h (p := fun x => g x = 0)).2⟩
  · have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun v => f (c.pt v)) (g := fun v => g (c.pt v))
      (by rintro _ ⟨x, b, rfl⟩; exact (complex_analytic_iff_lem_56 c (o x b).1).1 (a x b).1)
      (by rintro _ ⟨x, b, rfl⟩; exact (complex_analytic_iff_lem_56 c (o x b).1).1 (a x b).2)
      (p.image c.cd (c.matrix_linear_eq_lem_6810.2.mono fun x b => (o x b).1)) ⟨y, h, rfl⟩ ((poly_iff_lem_26 c (o y h).1).1 e) ⟨x, hx, rfl⟩
    simpa only [(c.bij.2 x (o x hx).1).2.1] using this

end PureShimura.MatrixLinearNs826.Ab
