import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

private lemma poly_deriv_ne_zero_of_mvpoly_lem_6 {d : Type} (P : Polynomial (MvPolynomial d ℂ))
    (h : MvPolynomial d ℂ) (sep : ∃ u v, u * P + v * Polynomial.derivative P = Polynomial.C h)
    (w : d → ℂ) (y : ℂ) (hw : MvPolynomial.eval w h ≠ 0) (hy : zmodDef_250 P w y = 0) :
    zmodDef_250 (Polynomial.derivative P) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := sep
  have key := congrArg (fun R => zmodDef_250 R w y) huv
  simp only [zmodDef_250, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at key hy ⊢
  rw [hy, mul_zero, zero_add] at key
  intro h0
  rw [h0, mul_zero] at key
  exact hw key.symm

theorem polynomial_rings_eq_lem_7362 : IsComplexAnalyticEqPred98 := by
  intro val_fld_5594 val_fld_6320 g m d e _ _ _ U Q polynomial_rings_lt_lem_158 q0 h_exists_hyp_20
  classical
  obtain ⟨hh, h_step_hyp_61992, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := h_exists_hyp_20
  have diff_deriv_eq_lem_12 : ∀ j, zmodDef_250 (Polynomial.derivative (Q.P j)) polynomial_rings_lt_lem_158 (Sum.elim (U.x q0.1) q0.2 j) ≠ 0 :=
    fun j => poly_deriv_ne_zero_of_mvpoly_lem_6 _ _ (Q.sep j) polynomial_rings_lt_lem_158 _ hh (witt_subspace_prop_of_mvpoly_poly_lem_138 j)
  choose y h_step_hyp_53366 h_ne_zero_hyp_688 _ h_step_hyp_10272 using fun j => val_fld_5594 d (Q.P j) polynomial_rings_lt_lem_158 _ (witt_subspace_prop_of_mvpoly_poly_lem_138 j) (diff_deriv_eq_lem_12 j)
  obtain ⟨f, hf⟩ := U.core_arithmetic_eq_lem_19028 q0.1 h_step_hyp_61992
  have h_analytic_hyp_26 : AnalyticAt ℂ U.x q0.1 := U.matrix_linear_eq_lem_6810 q0.1 h_step_hyp_61992
  have h_step_hyp_51414 : AnalyticAt ℂ (fun v (p : complexAnalyticDef_106 g) => U.x v (f p)) q0.1 :=
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp h_analytic_hyp_26 (f p)
  obtain ⟨ψ, h_step_hyp_8654, hψφ, -⟩ := val_fld_6320 (complexAnalyticDef_106 g) (fun v p => U.x v (f p)) q0.1 h_step_hyp_51414 hf
  have core_arithmetic_prop_lem_2620 : (fun w (p : complexAnalyticDef_106 g) => y (Sum.inl (f p)) w) polynomial_rings_lt_lem_158 = fun p => U.x q0.1 (f p) := by
    funext p
    exact h_ne_zero_hyp_688 (Sum.inl (f p))
  refine ⟨fun w => (ψ (fun p => y (Sum.inl (f p)) w), fun k => y (Sum.inr k) w), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (h_step_hyp_8654.comp_of_eq (analyticAt_pi_iff.mpr fun p => h_step_hyp_53366 _) core_arithmetic_prop_lem_2620) ?_
    exact analyticAt_pi_iff.mpr fun k => h_step_hyp_53366 _
  · refine Prod.ext ?_ (funext fun k => h_ne_zero_hyp_688 (Sum.inr k))
    show ψ ((fun w (p : complexAnalyticDef_106 g) => y (Sum.inl (f p)) w) polynomial_rings_lt_lem_158) = q0.1
    rw [core_arithmetic_prop_lem_2620]
    exact hψφ.self_of_nhds
  · have hcont : ∀ j, ContinuousAt
        (fun p : (d → ℂ) × TensorLiouvilleUltraNs g e => (p.1, Sum.elim (U.x p.2.1) p.2.2 j)) (polynomial_rings_lt_lem_158, q0) := by
      intro j
      refine continuousAt_fst.prodMk ?_
      cases j with
      | inl i =>
        exact ((analyticAt_pi_iff.mp h_analytic_hyp_26 i).continuousAt).comp (x := (polynomial_rings_lt_lem_158, q0))
          (f := fun p : (d → ℂ) × TensorLiouvilleUltraNs g e => p.2.1) continuous_snd.fst.continuousAt
      | inr k =>
        exact ((continuous_apply k).comp continuous_snd.snd).continuousAt
    have hroots := Filter.eventually_all.2 fun j => Filter.Tendsto.eventually (hcont j) (h_step_hyp_10272 j)
    have h_step_hyp_16948 := Filter.Tendsto.eventually (continuous_snd.fst.tendsto (polynomial_rings_lt_lem_158, q0)) hψφ
    filter_upwards [hroots, h_step_hyp_16948] with p hp h_norm_hyp hs
    have key : ∀ j, Sum.elim (U.x p.2.1) p.2.2 j = y j p.1 := fun j => hp j (hs.2.2 j)
    refine Prod.ext ?_ (funext fun k => key (Sum.inr k))
    calc p.2.1 = ψ (fun q => U.x p.2.1 (f q)) := h_norm_hyp.symm
      _ = ψ (fun q => y (Sum.inl (f q)) p.1) := by
        congr 1
        funext q
        exact key (Sum.inl (f q))

end PureShimura.ComplexAnalyticNs6
