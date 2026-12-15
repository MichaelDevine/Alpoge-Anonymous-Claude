import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticExists
import Proofs.PolynomialRings.CoreArithmeticNs2402DetEq136
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16
open Matrix PureShimuraBounds PureShimuraBounds.PolynomialRingsNs274

theorem det_prop_of_matrix_lem_16 (R n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) (b : ContainsSpecialLinear R) (c : n ≤ R) (h : ∀ i j, PolynomialRingsNs410 R (P i j)) :
    PolynomialRingsNs410 (A 9 R) P.det⁻¹ ∧ ∀ i j, PolynomialRingsNs410 (A 9 R) (P⁻¹ i j) := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have c' : Fintype.card (Fin n) ≤ R := by simpa using c
  have hd : PolynomialRingsNs410 (tensorPower^[12] R) P.det := PureShimuraBounds.K.CoreArithmeticNs2402.det_eq_lem_136 t c' h
  have hadj : ∀ i j, PolynomialRingsNs410 (tensorPower^[12] R) (P.adjugate i j) := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine PureShimuraBounds.K.CoreArithmeticNs2402.det_eq_lem_136 t c' fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simpa using polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := 1) (R := R) (by norm_num; omega) (by omega)
      · simpa using polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := 0) (R := R) (by norm_num) (by omega)
    · exact h _ _
  have up : tensorPower^[16] R ≤ A 9 R := (mvpoly_poly_le_lem_174 b).trans (mono_eq_lem_126 (by norm_num) R)
  have up' : tensorPower^[12] R ≤ A 9 R := (polynomial_rings_le_lem_1484 (by norm_num) R).trans up
  refine ⟨PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 (PureShimuraBounds.K.MatrixLinearNs2644.poly_coeff_nat_deg_ne_zero_lem hd) up', fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have m := card_sum_le_lem_134 (PureShimuraBounds.K.MatrixLinearNs2644.poly_coeff_nat_deg_ne_zero_lem hd) (hadj i j) (t.trans (polynomial_rings_le_lem_384 12 R))
  rw [← Function.iterate_add_apply] at m
  exact PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 m up

theorem core_arithmetic_eq_lem_18996 : IsDetLePred := fun R n P b c h => det_prop_of_matrix_lem_16 R n P b c h

end PureShimuraBounds.CoreArithmeticNs3352.CoreArithmeticNs16
