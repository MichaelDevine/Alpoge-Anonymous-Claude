import Proofs.CoreArithmetic.CoreArithmeticNs634WittSubspaceEq
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs634
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℝ} {N : Fin a → IsPolynomialRingsEqPred490 D.n ℝ} {p : CoreArithmeticNs1920 D.n ℝ}

theorem norm_sum_le_lem_4 (N : Fin a → IsPolynomialRingsEqPred490 D.n ℚ) (k) : matrix_linear_prop_of_prime_lem_26 (∑ j ∈ Iic k, N j) = U (matrix_linear_prop_of_prime_lem_26 ∘ N) (complex_analytic_eq_lem_4 k) := funext fun i => by
  rw [← filter_ge_eq_Iic, sum_filter]
  simp [matrix_linear_prop_of_prime_lem_26, U, complex_analytic_eq_lem_4, apply_ite, ite_apply]
theorem nu_2 (l : a ≤ X) (v : ∀ j, ‖N j‖ ≤ X) (k) : ‖U N (complex_analytic_eq_lem_4 k)‖ ≤ (X : ℝ) ^ 2 :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (X : ℝ) fun j _ => by rw [complex_analytic_eq_lem_4]; split_ifs <;> simp [v j]).trans
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; gcongr))
theorem sumProdDef_16 (b : ContainsSpecialLinear X) (s : ConvexMeasurePermNs D.L X) (v : AbelianHeightsNs314 X 1 p) (u : ‖x‖ ≤ X) : AbelianHeightsNs314 X 18 (q p x) :=
  have n := s.1
  have c := (schemes_curves_prop_lem_1272 s (wittSubspaceDef_30 u)).mul n (schemes_curves_prop_lem_1272 s (wittSubspaceDef_30 u))
  (v.mvpoly_poly_eq_lem_4.mul n (k' := 14) (M' := D.exp_norm_exists_lem_6 x) fun i j => (abs_neg _).trans_le ((core_arithmetic_eq_lem_4774 s).mul n (AbelianHeightsNs314.add (k := 8) b (fun i j => by
    have := card_abs_prod_le_lem b (Nat.zero_le 8)
    rw [one_apply]; split_ifs
    exacts [by simpa using this, by simp]) (by rw [two_smul, sq]; exact c.add b c)) i j)).mul n v
theorem matrix_det_sum_eq_lem (Q : CoreArithmeticNs1920 n ℤ) : (MatrixLinearNs2372.matrixMatrixDef_80 Q).det = Q.det := ((Int.castRingHom ℝ).map_det Q).symm
theorem core_arithmetic_eq_lem_9792 (b : ContainsSpecialLinear X) (s : ConvexMeasurePermNs D.L X) : AbelianHeightsNs314 X (D.n + 4 * D.n) (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ :=
  AbelianHeightsNs314.core_arithmetic_eq_lem_90 (P := matrix_linear_mem_lem_2370 D.L ℤ) b s.1 (fun e => det_ne_zero_lem_14 (R := ℝ) D.mem ((matrix_det_sum_eq_lem (matrix_linear_mem_lem_2370 D.L ℤ)).trans (by rw [e, Int.cast_zero]))) (core_arithmetic_eq_lem_4774 s)
theorem euclid_norm_eq_lem_8 {v : IsPolynomialRingsEqPred490 n ℚ} (s : ∀ i, PolynomialRingsNs410 X (v i)) : ‖matrix_linear_prop_of_prime_lem_26 v‖ ≤ X + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  show |(v i : ℝ)| ≤ _
  simpa using (K.MatrixLinearNs2644.norm_le_lem_130 X _ (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (s i))).1
theorem polyDef_8 {e : IsPolynomialRingsEqPred490 D.n ℚ} (t : ad D.L ℚ e ^ 3 = 0) : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 e) ^ 3 = 0 := by
  rw [matrix_eq_lem_2154]
  exact (map_pow (Rat.castHom ℝ).mapMatrix _ 3).symm.trans (by rw [t, map_zero])
theorem norm_sum_le_lem {t : Fin a → ℝ} (matrix_linear_eq_lem_6810 : Antitone t) (t0 : ∀ j, 0 ≤ t j) : Antitone fun k => if c : k < a then t ⟨k, c⟩ else 0 := fun i j e => by
  dsimp only; split_ifs
  exacts [matrix_linear_eq_lem_6810 e, by omega, t0 _, le_rfl]

end PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs634
