import Proofs.TensorLiouville.NMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.CoreArithmeticNs1052
open Matrix Complex Filter Topology PureShimura.PolynomialRingsNs280 Metric

theorem IsMvpolyPolyCardExistsPred10 : IsTensorLiouvilleExistsPred64 := fun _ a => a.IsMvpolyPolyCardExistsPred10.imp fun _ h _ ⟨t, ht, x, hx, e⟩ => ⟨t, ht, x, hx, e, h t ht x hx _ e⟩

theorem artin_galois_eq_lem_4962 : IsAnalyticExpEventuallyPred := fun D M κ _ θ 𝒯 _ _ B a x₀ h => by
  obtain ⟨Θ, matrix_linear_eq_lem_6810, -, h_eq_hyp_66, h0, e⟩ := B.ext a
  obtain ⟨u, v, hu, core_arithmetic_eq_lem_15176, mvpoly_poly_ideal_mem_lem_34, schemesCurvesDef_666, s⟩ := generalized_tube_lemma (isCompact_closedBall (0 : Fin a.m → ℂ) 1)
    (isCompact_singleton (x := D.co D.y₀ x₀)) (isOpen_analyticAt ℂ Θ) fun p m => matrix_linear_eq_lem_6810 p ⟨m.1, x₀, h, m.2.symm⟩
  obtain ⟨δ, d0, d⟩ := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).exists_thickening_subset_open hu mvpoly_poly_ideal_mem_lem_34
  rw [thickening_closedBall d0 zero_le_one] at d
  obtain ⟨δ', h_finrank_le_hyp_128, d'⟩ := Metric.isOpen_iff.1 core_arithmetic_eq_lem_15176 _ (schemesCurvesDef_666 rfl)
  have c : ∀ᶠ η : ℝ in 𝓝 0, Real.exp (Real.pi * η / M) < δ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using d0)
  obtain ⟨η, ⟨c1, c2, matrix_linear_eq_lem_12938⟩, val_fld_3528⟩ := (((c.and ((gt_mem_nhds h_finrank_le_hyp_128).and (gt_mem_nhds h0))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨η, val_fld_3528, Θ, fun p m => s ⟨d (ball_subset_ball c1.le m.1), d' (ball_subset_ball c2.le m.2)⟩,
    (e x₀ h).mono fun x k z y hz => k z y fun j => (neg_lt_neg matrix_linear_eq_lem_12938).trans (hz j)⟩

end PureShimura.N.CoreArithmeticNs1052
