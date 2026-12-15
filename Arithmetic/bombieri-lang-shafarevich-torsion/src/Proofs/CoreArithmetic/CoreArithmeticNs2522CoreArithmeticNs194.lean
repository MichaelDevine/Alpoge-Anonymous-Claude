import Proofs.CoreArithmetic.CoreArithmeticNs2522DetMatrix

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure CoreArithmeticNs194 (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  det_eq_lem_278 : (ν → ℤ) × (ν → ℤ)
  prop_fld_302 : ∀ l, ∃ l', map (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l'
  prop_fld_32 : ∀ l, ∃ l', map.symm (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def CoreArithmeticNs194.MatrixLinearNs1850 (T : CoreArithmeticNs194 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, convex_measure_exists_lem_240 W (T.map a) = A *ᵥ convex_measure_exists_lem_240 Ω a) ∧
    ∀ a, CoreArithmeticNs1748 Ω a = κ * mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (CoreArithmeticNs1748 W) (T.map a)

end CoreArithmeticNs2522
