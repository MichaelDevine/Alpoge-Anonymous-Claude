import Proofs.MatrixLinear.QMatrixLinearEqPart2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1968CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K PureShimura.L Filter Topology PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open PolynomialRingsNs1684 (PolynomialRingsNs232 val_iff_lem_8 ConvexMeasureSitesNs matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ}
section
variable {s : PolynomialRingsNs1658} {E E' : MatrixLinearNs718 s D} {q : CoreArithmeticNs1920 s.s.N ℂ} {Z : IsPolynomialRingsEqPred490 s.s.N ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
end
theorem polynomial_rings_eq_lem_3676 (pd : ArtinGaloisNs40) (matrixLinearDef_1292 : IsMatrixLinearExistsPred392) (lp : IsMatrixLinearIffPred88) (mvpoly_poly_le_of_submodule_lem : IsMatrixLinearExistsPred224) (val_fld_3346 : F.PolynomialRingsNs1912) : IsCoreArithmeticEqPred2096 := fun ln norm_sum_eq_lem_28 IsMvpolyPolySumEqZeroPred pos li D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c₁, h, pos⟩ := pos D C g IsCoreArithmeticExistsPred526
  obtain ⟨c₂, -, li⟩ := li D C g IsCoreArithmeticExistsPred526
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have IsMatrixLinearLePred76 := ((p2 _ _ (((p2 U h l).2 _ (matrix_linear_eventually_of_submodule_lem (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have h_step_hyp_25772 := ((p2 _ _ (((p2 U' h' l').2 _ (matrix_linear_eventually_of_submodule_lem (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := complex_analytic_exists_lem_68 (j := 1) s
  obtain ⟨Z', s', z⟩ := complex_analytic_exists_lem_68 (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)) z
  subst e1
  have mvpolyPolyIdealDef_138 := (p2 U h l).1 M k y E a
  have matrix_linear_eq_lem_9940 : h⁻¹ * E' * coeff_deg_sum_mem_lem α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have matrix_linear_eq_lem_662 : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := matrix_linear_eq_lem_4890 (q := h'⁻¹ * h) (complex_analytic_eq_lem_962 mvpolyPolyIdealDef_138 b matrix_linear_eq_lem_9940) (by rw [matrix_linear_eq_lem_662]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := complex_analytic_exists_lem_36 ln mvpolyPolyIdealDef_138 s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : CoreArithmeticNs1946 e.toPolynomialRingsNs1658 (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => mvpoly_poly_eq_lem_4 α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (PolynomialRingsNs8 e.toPolynomialRingsNs1658 · · (mvpoly_poly_eq_lem_4 α (w z))) matrix_linear_eq_lem_662 (mulVec_smul _ z Z)).mp (matrix_linear_eq_lem_7112 (matrix_eq_lem_2598 u b matrix_linear_eq_lem_9940) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, linear_recurrence_eq_lem_96, f1⟩ := (norm_sum_eq_lem_28 D C p e.v k₀ M wt m.1 m.2.1).2.1 x IsMatrixLinearLePred76
  obtain ⟨κ', f', h_ne_zero_hyp_328, h_log_le_hyp_674⟩ := (norm_sum_eq_lem_28 D C p e.v k₀ M wt m.1 m.2.1).2.1 x' h_step_hyp_25772
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (h_log_le_hyp_674 a)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := complex_analytic_eq_lem_1012 IsMvpolyPolySumEqZeroPred e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [core_arithmetic_eq_lem_15176]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [core_arithmetic_eq_lem_15176]) r'
  refine matrix_linear_exists_of_mvpoly_poly_lem_6 (C := C) pd matrixLinearDef_1292 lp mvpoly_poly_le_of_submodule_lem val_fld_3346 b m.1 m.2.1 IsMatrixLinearLePred76 h_step_hyp_25772 fun j P mvpolyPolyDef_950 u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1266 mvpolyPolyDef_950]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (mvpoly_poly_eq_lem_4 α (w z)) * C.θ M (mvpoly_poly_eq_lem_4 α (w z)) a.2 /
    C.θ 3 (mvpoly_poly_eq_lem_4 α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact coeff_eq_lem_286 (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x IsMatrixLinearLePred76)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero linear_recurrence_eq_lem_96 (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero h_ne_zero_hyp_328 (pow_ne_zero _ (s2' a).1.2.1))))
end PureShimura.CoreArithmeticNs1968.Q
