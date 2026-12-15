import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.MatrixLinear.WMatrixLinearNs2044
import Proofs.CoreArithmetic.NMatrixCoeffMatrix
import Proofs.PolynomialRings.GAbsLe1170
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.CombinatoricsGraph.NMvpolyPolyTot

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open Matrix

theorem core_arithmetic_exists_lem_1004 {R : ℕ} (h : 1 ≤ R) : ack 5 (R + 10) ≤ A 1 R := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
  show ack 5 (m + 1 + 10) ≤ ack 6 (m + 1)
  rw [show ack 6 (m + 1) = ack 5 (ack 6 m) from ack_succ_succ 5 m]
  refine ack_mono_right 5 ?_
  have h1 : 2 ^ (m + 5) = 2 ^ m * 32 := by rw [pow_add]; norm_num
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 := Nat.lt_two_pow_self (n := 2 ^ (m + 5))
  have h4 := PureShimuraBounds.N.matrix_linear_mem_of_mvpoly_poly_lem_134 m
  omega
theorem core_arithmetic_le_lem_1042 {k R : ℕ} (h : 1 ≤ R) (l : k ≤ 5) : CoreArithmeticNs1418.E k R ≤ A 1 R :=
  (CoreArithmeticNs1418.G.abs_le_lem_1644 (lt_ack_right 5 R).le k).trans ((ack_mono_right 5 (by omega)).trans (core_arithmetic_exists_lem_1004 h))
theorem core_arithmetic_le_lem_2682 {n R : ℕ} (hR : ContainsSpecialLinear R) (hn : n ≤ R) : MatrixLinearNs2372.N.zmodZmodDef n ≤ A 1 R := by
  have := CoreArithmeticNs1418.G.abs_le_lem_1282 (R := R) (g := n) hR hn
  have := core_arithmetic_le_lem_1042 (k := 1) (R := R) (by unfold ContainsSpecialLinear at hR; omega) (by norm_num)
  omega
theorem core_arithmetic_prop_of_matrix_lem_8 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : MatrixLinearNs2372.ConvexMeasureNs1494 c Q χ) (h0 : 0 ≤ c') (l : c' ≤ c) :
    MatrixLinearNs2372.ConvexMeasureNs1494 c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))
theorem core_arithmetic_eq_lem_25688 : IsComplexAnalyticExistsPred50 := fun n R hR hn Q hQ => by
  obtain ⟨-, H⟩ := PureShimuraBounds.W.core_arithmetic_exists_lem_600 MatrixLinearNs2372.N.core_arithmetic_eq_lem_13734 MatrixLinearNs2372.abelian_heights_eq_lem_1568 n
  obtain ⟨P, χ, w⟩ := H Q hQ
  have abelianHeightsDef_526 : (0 : ℝ) < MatrixLinearNs2372.N.zmodZmodDef n := by exact_mod_cast MatrixLinearNs2372.N.abelian_heights_lt_lem_88 n
  have r1 : (MatrixLinearNs2372.N.zmodZmodDef n : ℝ) ≤ A 1 R := by exact_mod_cast core_arithmetic_le_lem_2682 hR hn
  exact ⟨P, χ, core_arithmetic_prop_of_matrix_lem_8 w (by positivity) (one_div_le_one_div_of_le abelianHeightsDef_526 r1)⟩

end PureShimuraBounds.PolynomialRingsNs736
