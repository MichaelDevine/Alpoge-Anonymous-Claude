import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

theorem complex_analytic_eq_lem_278 : IsComplexAnalyticEqPred280 := by
  intro val_fld_4958 val_fld_6320 g m d1 d2 _ _ _ U v1 C α ρ a hP R
  obtain ⟨u1, hu1⟩ := R.abs_ne_zero_of_mvpoly_poly_lem_22.ne
  have h_step_hyp_192 : α u1 ∈ C.W := hP.mem (R.sub hu1)
  let φ : complexAnalyticDef_90 g → complexAnalyticDef_106 g → ℂ := fun y p => U.x y (C.f p)
  have h_step_hyp_51414 : AnalyticAt ℂ φ (α u1) :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 (α u1) (C.sub h_step_hyp_192)) (C.f p)
  obtain ⟨ψ, h_step_hyp_8654, hleft, hright⟩ := val_fld_6320 (complexAnalyticDef_106 g) φ (α u1) h_step_hyp_51414 (C.artin_galois_eq_lem_7100 (α u1) h_step_hyp_192)
  have h_step_hyp_34334 : ψ (φ (α u1)) = α u1 := hleft.self_of_nhds
  have hw1 : a u1 ∈ R.D := R.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu1
  let val_fld_48 : (d1 ⊕ d2 → ℂ) → complexAnalyticDef_106 g → ℂ := fun w p => R.ξ w (C.f p)
  have h_mem_hyp_3004 : ∀ w ∈ R.D, AnalyticAt ℂ val_fld_48 w := fun w hw =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (R.analytic_fld w hw) (C.f p)
  have h_mem_hyp_4222 : ∀ u ∈ R.Δ, val_fld_48 (a u) = φ (α u) := fun u hu => by
    funext p
    simp only [val_fld_48, φ, (R.val u hu).2.1]
  have h_analytic_hyp_6 : AnalyticOnNhd ℂ (fun w => (R.artinGaloisDef_1108 w).det) R.D :=
    ((val_fld_4958 ℂ _ R.D).2.2 _ R.artinGaloisDef_1108 R.convexMeasureDef_704).1
  have h_step_hyp_29404 : (R.artinGaloisDef_1108 (a u1)).det ≠ 0 := by
    rw [(R.val u1 hu1).2.2, ComplexAnalyticNs122.G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ h_step_hyp_192).1)) (C.ne _ h_step_hyp_192).2
  let s : (d1 ⊕ d2 → ℂ) → complexAnalyticDef_90 g := fun w => ψ (val_fld_48 w)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 (a u1), w ∈ R.D ∧ AnalyticAt ℂ s w ∧ s w ∈ C.W ∧ (R.artinGaloisDef_1108 w).det ≠ 0 ∧
      ∀ p, U.x (s w) (C.f p) = R.ξ w (C.f p) := by
    have hT : Tendsto val_fld_48 (𝓝 (a u1)) (𝓝 (φ (α u1))) := by
      have h := (h_mem_hyp_3004 _ hw1).continuousAt.tendsto
      rwa [h_mem_hyp_4222 u1 hu1] at h
    have hz : ∀ᶠ z in 𝓝 (φ (α u1)), AnalyticAt ℂ ψ z ∧ ψ z ∈ C.W ∧ φ (ψ z) = z :=
      h_step_hyp_8654.eventually_analyticAt.and
        (Filter.Eventually.and (h_step_hyp_8654.continuousAt.preimage_mem_nhds
          (by rw [h_step_hyp_34334]; exact C.isOpen.mem_nhds h_step_hyp_192)) hright)
    filter_upwards [R.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw1, hT.eventually hz,
      (h_analytic_hyp_6 _ hw1).continuousAt.eventually_ne h_step_hyp_29404] with w h_mem_hyp_2902 hzw hd
    exact ⟨h_mem_hyp_2902, hzw.1.comp (h_mem_hyp_3004 w h_mem_hyp_2902), hzw.2.1, hd, fun p => congrFun hzw.2.2 p⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_supp_subset_hyp_10 : ball (a u1) r ⊆ R.D := fun w hw => (hball w hw).1
  obtain ⟨V, h_scheme_hyp_2, hVo, h_mem_hyp_68⟩ := _root_.mem_nhds_iff.1 hleft
  have hΔ₁ : IsOpen (R.Δ ∩ a ⁻¹' ball (a u1) r) :=
    R.abs_ne_zero_of_mvpoly_poly_lem_22.matrix_linear_eq_lem_6810.continuousOn.isOpen_inter_preimage R.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen isOpen_ball
  have h_step_hyp_55418 : IsOpen ((R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V) :=
    ((hP.analytic_fld_2.continuousOn.mono R.sub).mono Set.inter_subset_left).isOpen_inter_preimage hΔ₁ hVo
  have h_subset_hyp_66 : (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V ⊆ R.Δ := fun u hu => hu.1.1
  exact ⟨{
    Δ := (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V
    D := ball (a u1) r
    Q := R.Q
    σ := R.σ
    ξ := R.ξ
    artinGaloisDef_1108 := R.artinGaloisDef_1108
    abs_ne_zero_of_mvpoly_poly_lem_22 :=
      { val_fld_3956 := isOpen_ball
        conv := convex_ball _ _
        isOpen := h_step_hyp_55418
        ne := ⟨u1, ⟨hu1, mem_ball_self hr⟩, h_mem_hyp_68⟩
        matrix_linear_eq_lem_6810 := R.abs_ne_zero_of_mvpoly_poly_lem_22.matrix_linear_eq_lem_6810.mono h_subset_hyp_66
        maps := fun u hu => hu.1.2
        ind := fun u hu => R.abs_ne_zero_of_mvpoly_poly_lem_22.ind u (h_subset_hyp_66 hu) }
    sub := h_subset_hyp_66.trans R.sub
    polynomial_rings_eq_lem_5700 := fun u hu => R.polynomial_rings_eq_lem_5700 u (h_subset_hyp_66 hu)
    analytic_fld_4 := R.analytic_fld_4.mono h_supp_subset_hyp_10
    analytic_fld := R.analytic_fld.mono h_supp_subset_hyp_10
    convexMeasureDef_704 := fun i j => (R.convexMeasureDef_704 i j).mono h_supp_subset_hyp_10
    prop_fld_968 := fun p => by
      obtain ⟨P, hP0, h_step_hyp_56208⟩ := R.prop_fld_968 p
      exact ⟨P, hP0, fun w hw => h_step_hyp_56208 w (h_supp_subset_hyp_10 hw)⟩
    mvpoly_poly_exists_lem_76 := fun w hw => R.mvpoly_poly_exists_lem_76 w (h_supp_subset_hyp_10 hw)
    val := fun u hu => R.val u (h_subset_hyp_66 hu)
    s := s
    card_ne_zero_of_mvpoly_poly_lem := fun w hw => (hball w hw).2.1
    matrix_linear_eventually_lem_18 := fun w hw => ⟨(hball w hw).2.2.1, (hball w hw).2.2.2.1, (hball w hw).2.2.2.2⟩
    val_prod_le_lem := fun u hu => by
      show ψ (val_fld_48 (a u)) = α u
      rw [h_mem_hyp_4222 u (h_subset_hyp_66 hu)]
      exact h_scheme_hyp_2 hu.2 }⟩

end PureShimura.ComplexAnalyticNs6
