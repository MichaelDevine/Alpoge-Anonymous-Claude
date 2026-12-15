import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.WittSubspace.TWittSubspace234
import Proofs.CoreArithmetic.CoreArithmeticNs896ArtinGaloisNs394
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticNe
import Proofs.WittSubspace.WittSubspaceNs748AbsSumExists
set_option autoImplicit false

open CoreArithmeticNs1168.K

theorem CanonicalHeights.WittSubspaceNs748.cont_eq_lem {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 W) : Continuous (suppCoeffDef 4 W) := by
  have d : Differentiable ℂ (abelianHeightsDef_556 4 W) := differentiableOn_univ.1
    (analytic_eq_of_diff_on_diff_lem_10 (Ω := fun _ => W) (z := fun u : Fin g → ℂ => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 4).differentiableOn
  refine continuous_pi fun b => ComplexAnalyticNs154.cont_eq_lem_16 (Ω := W) (k := ((4 : ℕ) : ℝ) ^ 2) ⟨fun z => abelianHeightsDef_556 4 W z b, differentiable_pi.1 d b, fun a => ?_⟩
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact congrFun (h.complex_analytic_eq_lem_190 4 a) b

theorem CanonicalHeights.P.matrix_linear_nonempty_lem_12 : CanonicalHeights.IsPolynomialRingsExistsPred100 := by
  intro h e W c ε θ finrankDef_12
  obtain ⟨⟨L, hL⟩, T, x, τ, h1, h2, h3⟩ := CanonicalHeights.WittSubspaceNs748.matrix_linear_prop_of_matrix_lem e (AddMonoidHom.mk' PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem CoreArithmeticNs3620.core_arithmetic_lt_lem_658) CoreArithmeticNs3620.core_arithmetic_exists_lem_1374 (CanonicalHeights.WittSubspaceNs748.cont_eq_lem finrankDef_12.sg) (SchemesCurvesNs286.T.witt_subspace_eq_lem_3548 finrankDef_12.sg).ne (CoreArithmeticNs1650.CoreArithmeticNs896.core_arithmetic_eq_lem_1276 finrankDef_12)
    (fun i i' => by
      obtain ⟨P, p, q⟩ := (SchemesCurvesNs286.T.witt_subspace_eq_lem_3548 finrankDef_12.sg).law i i' Fin.elim0
      obtain ⟨M, hM⟩ := CanonicalHeights.WittSubspaceNs748.sum_prod_eq_of_mvpoly_poly_lem p
      exact ⟨M, fun a b => (hM _ _).symm.trans ((q a b).trans (mul_one _))⟩)
    (SchemesCurvesNs286.T.CoreArithmeticNs1946 h) fun v l m => by
      obtain ⟨l, rfl⟩ := SchemesCurvesNs286.T.SchemesCurvesNs448.schemes_curves_iff_lem_202.1 m
      exact ⟨_, finrankDef_12.sg.complex_analytic_eq_lem_546 (by decide) v l⟩
  exact ⟨⟨L, fun a b => funext (hL a b)⟩, T, inferInstance, x, τ, T.subtype, Subtype.val_injective, h1, h2, fun v c η q => ⟨⟨_, h3 v c η q⟩, rfl⟩⟩
