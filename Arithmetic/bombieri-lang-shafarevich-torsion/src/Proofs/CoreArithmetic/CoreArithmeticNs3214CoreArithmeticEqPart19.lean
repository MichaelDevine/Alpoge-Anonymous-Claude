import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.MatrixLinear.MatrixLinearNs2092ConvexMeasureEq
set_option autoImplicit false

namespace ProjectiveVarieties.CoreArithmeticNs3214
open MatrixLinearNs2092

theorem core_arithmetic_eq_lem_16486 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 := by
  intro L n Z
  have m := fun x : Z.M => mem_chart_source (E n) x
  have polynomial_rings_iff_lem_474 : ∀ (c : ComplexAnalyticNs64 n Z.M) x, x ∈ c.source → toP c (c x) = fderiv ℝ (chartAt (E n) x ∘ c.symm) (c x) := fun c x h => by
    rw [toP, c.left_inv h]; rfl
  have h_step_hyp_18344 : ∀ (c : ComplexAnalyticNs64 n Z.M) x, x ∈ c.source → convexMeasureDef_260 c (c x) = fderiv ℝ (c ∘ (chartAt (E n) x).symm) (chartAt (E n) x x) := fun c x h => by
    rw [convexMeasureDef_260, c.left_inv h]; rfl
  have tg : ∀ (c : ComplexAnalyticNs64 n Z.M) y, y ∈ c.target → ∃ x, x ∈ c.source ∧ c x = y := fun c y h => ⟨c.symm y, c.map_target h, c.right_inv h⟩
  have matrix_linear_le_lem_2338 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → ∀ x₀ x, x ∈ c.source → x ∈ (chartAt (E n) x₀).source → R c (chartAt (E n) x₀) x := fun c h x₀ x p q => h x₀ x ⟨p, q⟩
  have nn : ∀ A : E n →L[ℝ] E n, IsConvexMeasureEqPred100 A → 0 ≤ A.det := fun A h => by
    obtain ⟨k, ⟨G⟩⟩ := L.CoreArithmeticNs3954 n
    exact (sq_nonneg _).trans ((L.G2 n _ G).2.2.2.2.2 A h).2.1.ge
  refine ⟨fun c h => ⟨fun x₀ x p => ?_, fun y q => ?_⟩, fun x => ⟨(polynomial_rings_iff_lem_474 _ x (m x)).trans (deriv_mem_lem_10 (m x)), (h_step_hyp_18344 _ x (m x)).trans (deriv_mem_lem_10 (m x))⟩, fun c h y q => ?_,
    fun c c' h h' x p => ?_, fun c h x₀ x p => ?_, fun c h x₀ x p => ?_⟩
  · have h1 := diff_det_deriv_eq_lem (a := c) (b := chartAt (E n) x₀) (L.PolynomialRingsNs498 (E n) (E n)) (fun x p q => (h x₀ x ⟨p, q⟩).1) p.1 p.2
    have h2 := diff_det_deriv_eq_lem (a := chartAt (E n) x₀) (b := c) (L.PolynomialRingsNs498 (E n) (E n)) (fun x p q => (h x₀ x ⟨q, p⟩).2) p.2 p.1
    exact ⟨h1, h2, lt_of_le_of_ne (nn _ (matrix_linear_prop_of_mvpoly_poly_lem_16 (h x₀ x p).1)) (right_ne_zero_of_mul_eq_one (mvpoly_poly_eq_lem (core_arithmetic_eq_lem_90 p.1 p.2 h1 h2))).symm⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    rw [polynomial_rings_iff_lem_474 c x p, h_step_hyp_18344 c x p]
    exact ⟨matrix_linear_prop_of_mvpoly_poly_lem_16 (h x x ⟨p, m x⟩).1, matrix_linear_prop_of_mvpoly_poly_lem_16 (h x x ⟨p, m x⟩).2⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    have r := matrix_linear_le_lem_2338 c h x x p (m x)
    rw [polynomial_rings_iff_lem_474 c x p, h_step_hyp_18344 c x p]
    exact ⟨core_arithmetic_eq_lem_90 (m x) p r.2.1 r.1, core_arithmetic_eq_lem_90 p (m x) r.1 r.2.1, r.2.2⟩
  · have r := matrix_linear_le_lem_2338 c h x x p.1 (m x)
    have r' := matrix_linear_le_lem_2338 c' h' x x p.2 (m x)
    have s := r.trans (r'.symm p.2 (m x)) p.1 (m x) p.2
    rw [polynomial_rings_iff_lem_474 c x p.1, polynomial_rings_iff_lem_474 c' x p.2, h_step_hyp_18344 c x p.1, h_step_hyp_18344 c' x p.2]
    refine ⟨s.1, s.2.2, (diff_deriv_eq_lem _ p.1 p.2 s.1 r'.1).2, (diff_deriv_eq_lem c' (m x) p.1 r.2.1 s.1).2, core_arithmetic_eq_lem_90 p.1 p.2 s.1 s.2.1, fun k k' => ?_⟩
    have d := (abelian_heights_lt_lem_46 c' p.1 (m x) (k x x ⟨p.1, m x⟩).1 (k' x x ⟨p.2, m x⟩).2).1
    exact ⟨d, matrix_linear_prop_of_mvpoly_poly_lem_16 d⟩
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    have r : R c' c x := ⟨r1, sym q p.1 r1 r2.ne', r2⟩
    exact (r.symm q p.1).trans (matrix_linear_le_lem_2338 c' h' x₀ x q p.2) p.1 q p.2
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    exact ⟨(abelian_heights_lt_lem_46 _ p.1 q r2 (h' x₀ x ⟨q, p.2⟩).1).1, (abelian_heights_lt_lem_46 c p.2 q (h' x₀ x ⟨q, p.2⟩).2 r1).1⟩

end ProjectiveVarieties.CoreArithmeticNs3214
