import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.MatrixLinear.MatrixLinearNs992MatrixLinearEq
set_option autoImplicit false

theorem ProjectiveVarieties.matrix_det_eq_lem_120 : ProjectiveVarieties.CoreArithmeticStruct302 → ProjectiveVarieties.IsAnalyticDerivSumExistsPred → ProjectiveVarieties.IsAnalyticDerivSumEqPred → ProjectiveVarieties.IsPolynomialRingsEqPred304 := by
  intro matrix_linear_eq_lem_7804 fl polynomial_rings_eq_lem_4466 s N n d a b p c θ k A _ _ _ _ _ δ F g m mu f f'
  funext φ
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (ProjectiveVarieties.MatrixLinearNs992.matrix_linear_eq_of_mvpoly_poly_lem_274 fun v => ?_)
  obtain ⟨r, Φ, abelianHeightsDef_526, rfl, h⟩ := fl p k A δ φ v
  obtain ⟨u, w⟩ := polynomial_rings_eq_lem_4466 s N n d a b 1 k A F _ Φ f Metric.isOpen_ball fun x => (h x).1
  obtain ⟨u', w'⟩ := polynomial_rings_eq_lem_4466 s N n d a b 1 k A _ _ Φ f' Metric.isOpen_ball fun x => (h x).1
  have q := m.invariant 1 _ _ _ (fun y => g.val.map (Φ y : A →+* ℂ)) u u' (fun i j => (h (g.val i j)).1)
    (fun y _ => ⟨ProjectiveVarieties.MatrixLinearNs992.matrix_det_sum_eq_lem _ g, ProjectiveVarieties.MatrixLinearNs992.combinatoricsGraphDef_36 (Φ y : A →+* ℂ) g (((matrix_linear_eq_lem_7804.mvpoly_poly_log_height_le_lem_8 s N d).2 A F mu).2.1 g)⟩) 0 (Metric.mem_ball_self abelianHeightsDef_526) fun _ => 1
  rw [ProjectiveVarieties.mvpolyPolyDef_720, ProjectiveVarieties.mvpolyPolyDef_720, w p δ v 0 _ fun x => (h x).2, w' p δ v 0 _ fun x => (h x).2, map_sum, map_sum] at q
  simp only [map_smul] at q
  exact q
