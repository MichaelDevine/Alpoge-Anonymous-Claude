import Proofs.ComplexAnalytic.ComplexAnalyticNs70MvpolyPolyIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.ComplexAnalyticNs70
open MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
theorem complex_analytic_eq_lem_336 : MvpolyPolyAnalyticStruct6 := fun N κ μ _ _ Ω θ k a₀ op matrix_linear_eq_lem_6810 li linear_recurrence_eq_lem_476 h core_arithmetic_iff_lem_206 => ⟨IsMatrixLinearPropPred linear_recurrence_eq_lem_476 h core_arithmetic_iff_lem_206, fun a g v m q₀ r => by
  have cn := (complex_analytic_eq_lem_754 g.hom linear_recurrence_eq_lem_476 Ω θ).symm.trans g.im
  obtain ⟨v₀, m₀, r₀⟩ := cn.le ⟨v, m, r⟩
  obtain ⟨Ψ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ : ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧ (∀ᶠ q in 𝓝 q₀, (q ∈ ArtinGaloisNs2926 Ω fun v => MatrixLinearNs98 a₀ (θ v)) →
      ConvexMeasureNs1122 (MatrixLinearNs98 a₀ (θ (Ψ q))) q) ∧ ∀ᶠ z in 𝓝 (v₀, q₀), ConvexMeasureNs1122 (MatrixLinearNs98 a₀ (θ z.1)) z.2 → Ψ z.2 = z.1 := by
    obtain ⟨t, -, P, -, b, c⟩ := inv' core_arithmetic_iff_lem_206 m₀
    obtain ⟨Ψ, a1, a2, a3⟩ := li v₀ m₀ _ ((c v₀ m₀ q₀ r₀).2 (b _ r₀))
    have t1 := (cont_eq_lem_212 P q₀).continuousAt.tendsto
    have ne := (AnalyticOnNhd.eval_mvPolynomial (P t) q₀ trivial).continuousAt.eventually_ne (b _ r₀)
    have t2 : Tendsto Prod.fst (𝓝 (v₀, q₀)) (𝓝 v₀) := continuousAt_fst
    have matrix_linear_le_lem_2088 : Tendsto Prod.snd (𝓝 (v₀, q₀)) (𝓝 q₀) := continuousAt_snd
    refine ⟨Ψ ∘ MatrixLinearNs98 P, a1.comp (cont_eq_lem_212 P q₀), ?_, ?_⟩
    · filter_upwards [t1.eventually a2, ne] with q h1 h2 ⟨y, core_arithmetic_le_lem_1694, r⟩
      have := (c y core_arithmetic_le_lem_1694 q r).2 h2
      exact IsConvexMeasureExistsPred2 (polynomial_rings_eq_lem_6634 h (IsConvexMeasureExistsPred2 (h1 ⟨y, core_arithmetic_le_lem_1694, this⟩) (mvpolyPolyIdealDef_138 this))) r
    · filter_upwards [(t2.prodMk_nhds (t1.comp matrix_linear_le_lem_2088)).eventually a3, matrix_linear_le_lem_2088.eventually ne, t2.eventually (op.mem_nhds m₀)] with z h1 h2 h3 r
      exact h1 ((c _ h3 _ r).2 h2)
  obtain ⟨s, s0, rfl⟩ := r
  have f1 : AnalyticAt ℂ (fun u => s • MatrixLinearNs98 a (θ u)) v := ((cont_eq_lem_212 a _).comp (matrix_linear_eq_lem_6810 v m)).fun_const_smul
  have e0 : Ψ (s • MatrixLinearNs98 a (θ v)) = v₀ := polynomial_rings_eq_lem_3516.self_of_nhds r₀
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fun u => Ψ (s • MatrixLinearNs98 a (θ u)) := ⟨_, rfl⟩
  have f2 : AnalyticAt ℂ Φ v := hΦ ▸ mvpoly_poly_eq_lem_1986.comp_of_eq' f1 rfl
  have e1 : Φ v = v₀ := hΦ ▸ e0
  have linear_recurrence_eq_lem_486 : ∀ᶠ u in 𝓝 v, ConvexMeasureNs1122 (MatrixLinearNs98 a₀ (θ (Φ u))) (MatrixLinearNs98 a (θ u)) := by
    filter_upwards [f1.continuousAt.tendsto.eventually polynomial_rings_eq_lem_4406, op.mem_nhds m] with u h1 h2
    exact hΦ ▸ IsConvexMeasureExistsPred2 (h1 (cn.le ⟨u, h2, s, s0, rfl⟩)) (mvpolyPolyIdealDef_138 ⟨s, s0, rfl⟩)
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := tendsto_iff_of_inj_lem f2 fun w polynomial_rings_lt_lem_158 => by
    obtain ⟨l, rfl, d⟩ := poly_eq_lem_2 v w
    have IsMatrixLinearExistsPred212 := d.continuousAt.tendsto
    have d1 := (matrix_linear_eq_lem_6810 _ m).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    generalize fderiv ℂ θ (l 0) w = w' at d1
    have d2 := ((cont_eq_lem_212 a₀ _).comp (matrix_linear_eq_lem_6810 _ m₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (f2.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d) e1.symm
    rw [polynomial_rings_lt_lem_158, map_zero] at d2
    obtain ⟨c, c0, e2⟩ := linear_recurrence_eq_lem_486.self_of_nhds
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (core_arithmetic_iff_lem_206 _ m₀).1
    have matrix_linear_eq_lem_9940 := fun i => convex_measure_eq_zero_lem_18 (((mvpoly_poly_coeff_ne_zero_lem_2 d1 (a i)).fun_mul (hasDerivAt_pi.1 d2 j)).fun_sub ((mvpoly_poly_coeff_ne_zero_lem_2 d1 (a j)).fun_mul (hasDerivAt_pi.1 d2 i)))
      ((IsMatrixLinearExistsPred212.eventually linear_recurrence_eq_lem_486).mono fun t ⟨s, _, e⟩ => by
        show MatrixLinearNs98 a (θ (l t)) i * MatrixLinearNs98 a₀ (θ (Φ (l t))) j - MatrixLinearNs98 a (θ (l t)) j * MatrixLinearNs98 a₀ (θ (Φ (l t))) i = 0
        rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    simp only [Function.comp_apply, Pi.zero_apply, mul_zero, add_zero, e1, sub_eq_zero] at matrix_linear_eq_lem_9940 e2 hj
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b * k * (c * MatrixLinearNs98 a₀ (θ v₀) j) = ∑ i, eval (θ (l 0)) (pderiv i (a j)) * w' i :=
      ⟨_, by rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476.ne') (mul_ne_zero c0 hj))]⟩
    obtain ⟨γ, matrixLinearDef_936, g1, g2⟩ : ∃ γ : ℂ → κ → ℂ, γ 0 = θ (l 0) ∧ HasDerivAt γ (w' - b • θ (l 0)) 0 ∧ ∀ᶠ t in 𝓝 0, ConvexMeasureNs1122 (θ (l t)) (γ t) := by
      have d3 := ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub 1
      exact ⟨fun t => (1 - b * t) • θ (l t), by simp, (d3.fun_smul d1).congr_deriv (by simp [sub_eq_add_neg]),
        (d3.continuousAt.eventually_ne (by simp)).mono fun t n => ⟨_, n, rfl⟩⟩
    rw [g.core_arithmetic_eq_lem_19028 _ ⟨_, m, 1, one_ne_zero, (one_smul _ _).symm⟩ (w' - b • θ (l 0)) (fun G u => (by
      have := convex_measure_eq_zero_lem_18 (mvpoly_poly_coeff_ne_zero_lem_2 g1 G) ((g2.and (IsMatrixLinearExistsPred212.eventually (op.mem_nhds m))).mono fun t n => u _ ⟨_, n.2, n.1⟩)
      rwa [matrixLinearDef_936] at this)) fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, coeff_eq_lem_692 (g.hom i)]
        refine sub_eq_zero.2 (mul_right_cancel₀ hj ?_)
        rw [matrix_linear_eq_lem_9940, ← hb, show eval (θ (l 0)) (a i) = c * MatrixLinearNs98 a₀ (θ v₀) i from congrFun e2 i]; ring] at g1
    obtain ⟨Θ, a1, -, a3⟩ := li _ m _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have core_arithmetic_le_lem_3474 := a1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 g1 matrixLinearDef_936.symm
    rw [map_zero] at core_arithmetic_le_lem_3474
    exact d.unique (core_arithmetic_le_lem_3474.congr_of_eventuallyEq ((((IsMatrixLinearExistsPred212.prodMk_nhds (matrixLinearDef_936 ▸ g1.continuousAt.tendsto)).eventually a3).and g2).mono
      fun t n => (n.1 n.2).symm))
  have matrix_linear_eq_lem_662 : J v₀ = v := e1 ▸ core_arithmetic_eq_lem_9840.self_of_nhds
  rw [e1] at mvpolyPolyDef_950 prop_fld_68
  have t1 : Tendsto Ψ (𝓝 (s • MatrixLinearNs98 a (θ v))) (𝓝 v₀) := e0 ▸ mvpoly_poly_eq_lem_1986.continuousAt.tendsto
  have t2 : Tendsto J (𝓝 v₀) (𝓝 v) := matrix_linear_eq_lem_662 ▸ mvpolyPolyDef_950.continuousAt.tendsto
  have matrix_linear_le_lem_2088 : Tendsto Prod.fst (𝓝 (v, s • MatrixLinearNs98 a (θ v))) (𝓝 v) := continuousAt_fst
  have matrix_linear_lt_lem_352 : Tendsto Φ (𝓝 v) (𝓝 v₀) := e1 ▸ f2.continuousAt.tendsto
  refine ⟨J ∘ Ψ, mvpolyPolyDef_950.comp_of_eq mvpoly_poly_eq_lem_1986 e0, ?_, ?_⟩
  · filter_upwards [polynomial_rings_eq_lem_4406, t1.eventually prop_fld_68, (t2.comp t1).eventually linear_recurrence_eq_lem_486] with q h1 h2 h3 u
    rw [Function.comp_apply, h2] at h3
    exact IsConvexMeasureExistsPred2 (mvpolyPolyIdealDef_138 h3) (h1 (cn.le u))
  · filter_upwards [((matrix_linear_lt_lem_352.comp matrix_linear_le_lem_2088).prodMk_nhds continuousAt_snd).eventually polynomial_rings_eq_lem_3516, matrix_linear_le_lem_2088.eventually linear_recurrence_eq_lem_486, matrix_linear_le_lem_2088.eventually core_arithmetic_eq_lem_9840] with z h1 h2 h3 u
    exact (congrArg J (h1 (IsConvexMeasureExistsPred2 h2 u))).trans h3⟩

end PureShimuraBounds.TensorLiouvilleNs194.ComplexAnalyticNs70
