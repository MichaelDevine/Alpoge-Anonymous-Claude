import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix PolynomialRingsNs410

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem combinatorics_graph_prop_lem_1286 (q : ℚ) : IsOfFinOrder (ex q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← matrix_exists_lem_124, ← sum_prod_mem_lem_78 q.num, ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem core_arithmetic_prop_lem_2496 {a b : V (Fin g)} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsOfFinOrder (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := matrix_linear_eq_lem_4696 l l'
  rw [← h₂, ← h₄, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have ideal_zmod_eventually_lem : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert combinatorics_graph_prop_lem_1286 (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem core_arithmetic_exists_lem_702 (h : MatrixLinearNs1282 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : MatrixLinearNs1568 (Fin g) 2) :
    ∃ (u : ℂ) (r : MatrixLinearNs1568 (Fin g) M), IsOfFinOrder u ∧ mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) (core_arithmetic_eq_lem_118 M l) = u * matrixMatrixDef_44 M Ω r := by
  obtain ⟨n, r, e⟩ := abelian_heights_exists_of_matrix_lem h M₀ hM l b
  refine ⟨_, r, ?_, (witt_subspace_ne_zero_lem_248 h _ b).symm.trans e⟩
  rw [← matrix_exists_lem_124]
  simpa using combinatorics_graph_prop_lem_1286 (n * (1 / M ^ (2 : ℕ)))

theorem sum_eq_lem_86 (h : MatrixLinearNs1282 Ω) (c : MatrixLinearNs1568 (Fin g) 8) :
    matrixMatrixDef_44 8 Ω c = ex (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * matrixSumMatrixDef_10 Ω c := by
  have e := witt_subspace_ne_zero_lem_248 h 0 c
  simp only [mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, zero_add, Complex.ofReal_zero, mul_zero, torus_fourier_ne_zero_lem, one_mul, core_arithmetic_nonempty_lem, matrixDef_10, of_apply] at e
  simp only [matrixMatrixDef_44, ← e, mvpoly_poly_ideal_eq_zero_lem_10, ex, Option.elim, one_mul, ← tsum_mul_left, matrixSumMatrixDef_10]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [IsConvexMeasureExistsPred2, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [artinGaloisDef_132]; push_cast; ring

theorem sum_exists_lem_96 (h : MatrixLinearNs1282 Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (r : MatrixLinearNs1568 (Fin g) M) :
    ∃ (u : MatrixLinearNs1568 (Fin g) 2 → ℂ) (s : _ → MatrixLinearNs1568 (Fin g) M) (t : _ → MatrixLinearNs1568 (Fin g) 8), (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * matrixMatrixDef_44 M Ω r ^ 4 = ∑ d, u d * (matrixMatrixDef_44 M Ω (s d) * matrixSumMatrixDef_10 Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : MatrixLinearNs1568 (Fin g) 2 → ℚ, ∀ a : Fin 4 → PolynomialRingsStruct384 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ) * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i + polynomialRingsDef_1072 b)) := (polynomial_rings_eq_lem_4538 h two_ne_zero).norm_sum_exists_of_card_lem
  have e := hc ![polynomialRingsDef_1072 r + polynomialRingsDef_1072 r, 0, 0, 0]
  have det_eq_lem_278 : ((2 : ℕ) : ℚ)⁻¹ • (polynomialRingsDef_1072 r + polynomialRingsDef_1072 r) = polynomialRingsDef_1072 r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (-polynomialRingsDef_1072 r)) = CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 r)) := (polynomial_rings_eq_lem_4538 h two_ne_zero).even _
  have real {m : ℕ} (b : MatrixLinearNs1568 (Fin g) m) : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) = IsConvexMeasureExistsPred2 b := by ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]
  have sum (b : MatrixLinearNs1568 (Fin g) 2) : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 r + polynomialRingsDef_1072 r + polynomialRingsDef_1072 b) = core_arithmetic_eq_lem_118 M (up r + up r) + IsConvexMeasureExistsPred2 b := by
    rw [core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, smul_add, ← witt_eq_of_prime_lem_20]
    ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]
  have zero : core_arithmetic_eq_lem_118 (ν := Fin g) 8 0 = 0 := by rw [core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_854, smul_zero]
  choose u s hu k using core_arithmetic_exists_lem_702 h M₀ hM (up r + up r)
  choose u' t hu' k' using core_arithmetic_exists_lem_702 h (M := 8) (by decide) (by decide) 0
  simp only [zero, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, zero_add, Complex.ofReal_zero, mul_zero, torus_fourier_ne_zero_lem, one_mul,
    sum_eq_lem_86 h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, det_eq_lem_278, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d => ((combinatorics_graph_prop_lem_1286 (c d + IsMatrixSumEqPred2 (polynomialRingsDef_1072 d) (polynomialRingsDef_1072 r + polynomialRingsDef_1072 r))).mul ((core_arithmetic_prop_lem_2496 (matrix_linear_exists_lem_354 d)
    (b := core_arithmetic_eq_lem_118 M (up r + up r)) ⟨M, _, M₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (combinatorics_graph_prop_lem_1286 (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)), ?_⟩
  rw [matrixMatrixDef_44, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : CoreArithmeticNs1748 Ω (core_arithmetic_eq_lem_118 M (up r + up r) + IsConvexMeasureExistsPred2 d) =
      ex ((-1 : ℤ) * sym (IsConvexMeasureExistsPred2 d) (core_arithmetic_eq_lem_118 M (up r + up r))) * (u d * matrixMatrixDef_44 M Ω (s d)) := by
    rw [← k, mvpoly_poly_eq_lem_4, ← mul_assoc, ← artin_galois_eq_lem_10166]
    simp [torus_fourier_ne_zero_lem]
  rw [this]
  ring

end CoreArithmeticNs2522
