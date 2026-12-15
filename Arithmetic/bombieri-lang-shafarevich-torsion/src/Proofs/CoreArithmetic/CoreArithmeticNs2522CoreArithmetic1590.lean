import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def coreArithmeticDef_1590 (κ : ℂ) (k : ℕ) (z : V (Fin h)) (l : (Fin h → ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 k l) (CoreArithmeticNs1748 W) z

structure CoreArithmeticNs1914 (v : V (Fin h) →ₗ[ℝ] V (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, convex_measure_exists_lem_240 W (v a) = M *ᵥ convex_measure_exists_lem_240 W a
  integral : ∀ l, ∃ m, v (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem m

structure CoreArithmeticNs596 (R : Subring ℂ) (r t : ℕ) (B : V (Fin h) → V (Fin h) → ℝ) (F : V (Fin h) → ℂ) : Prop where
  artin_galois_prop_lem_1672 : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = ex (v a ⬝ᵥ convex_measure_exists_lem_240 W a) * f (convex_measure_exists_lem_240 W a)) ∧ ∀ a b, v a ⬝ᵥ convex_measure_exists_lem_240 W b = v b ⬝ᵥ convex_measure_exists_lem_240 W a + B a b
  period : ∀ l x, ex (B (r ^ 2 • polynomial_rings_ne_zero_of_matrix_abs_lem l) x) * F (x + r ^ 2 • polynomial_rings_ne_zero_of_matrix_abs_lem l) = ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (core_arithmetic_eq_lem_118 (r ^ i) l) ∈ R

end CoreArithmeticNs2522
