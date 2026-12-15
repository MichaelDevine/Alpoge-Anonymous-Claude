import Proofs.CombinatoricsGraph.ComplexAnalyticNs108CombinatoricsGraphIff
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)

theorem polynomial_rings_eq_lem_7268 : IsComplexAnalyticEqPred56 := by
  intro prop_fld_68 complex_analytic_eq_lem_944 h_step_hyp_28986 h_step_hyp_27110 h_step_hyp_16652 g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have IsNormLePred22 : ConvexMeasureNs1758 h S := ⟨fun p hp => (hc.mem p hp).1, complex_analytic_eq_lem_944 g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := IsNormLePred22.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := analytic_mem_of_mvpoly_poly_lem_2 prop_fld_68 hc hH (IsNormLePred22.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let CoreArithmeticTypeclass2 : WittSubspaceNs134 g d e → TensorLiouvilleUltraNs g e → Prop := fun p witt_subspace_eq_lem_336 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (matrix_linear_eventually_lem_124 S b (p'.1 - b) Set.univ) (1, p'.2) (0, witt_subspace_eq_lem_336)
  have A1 : ∀ p ∈ S, ∃ witt_subspace_eq_lem_336, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_eq_lem_23628⟩ := h_step_hyp_16652 d _ h S b p.1 r σ IsNormLePred22 hb hr h1 h2
    refine ⟨witt_subspace_eq_lem_336, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually core_arithmetic_eq_lem_23628] with p' a1 a2
    rwa [a1] at a2
  have MatrixLinearNs2338 : ∀ p ∈ S, ∀ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 → CoreArithmeticTypeclass2 p core_arithmetic_exists_lem_182 → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, witt_subspace_eq_lem_336) (0, core_arithmetic_exists_lem_182) := by
    intro p hp witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((h_step_hyp_27110 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact h_step_hyp_28986 d _ h D S b witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 IsNormLePred22 hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have MatrixLinearNs224 : ∀ q, (b, q) ∈ S → CoreArithmeticTypeclass2 (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : matrix_linear_eq_lem_80, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 → CoreArithmeticTypeclass2 p' core_arithmetic_exists_lem_182 → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, witt_subspace_eq_lem_336) (0, core_arithmetic_exists_lem_182))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2 => ?_) (fun x y _ _ h1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (MatrixLinearNs224 q hq) (MatrixLinearNs224 q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2
    exact (MatrixLinearNs2338 x hx _ _ a1 h0).trans (MatrixLinearNs2338 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

end MatrixLinearNs2372.ComplexAnalyticNs108
