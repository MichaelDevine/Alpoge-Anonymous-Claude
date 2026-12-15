import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.ArtinGalois.MRingMatrix336

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace AbelianHeightsNs446.M.MatrixLinearNs1122

open MvPolynomial AbelianHeightsNs446 AbelianHeightsNs446.M Finset

section
variable (k : Type) [CommRing k]

theorem matrix_linear_eq_lem_5408 (i : Fin 5) : e k (X i) = ![0, 0, abelianHeightsDef_604 k ^ 2 - abelianHeightsDef_854 k, 4 * (abelianHeightsDef_604 k * abelianHeightsDef_854 k - abelianHeightsDef_766 k),
    6 * (abelianHeightsDef_604 k * abelianHeightsDef_766 k - abelianHeightsDef_854 k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem deriv_lt_lem_6 (i : Fin 5) : h k (X i) = ![0, 0, 2 * abelianHeightsDef_604 k, 4 * abelianHeightsDef_854 k, 6 * abelianHeightsDef_766 k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem deriv_lt_lem (i : Fin 5) : artin_galois_prop_of_ideal_lem_22 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [artin_galois_prop_of_ideal_lem_22, pderiv_X, Pi.single_apply]

theorem matrix_linear_eq_lem_7378 (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, abelianHeightsDef_604, abelianHeightsDef_854, abelianHeightsDef_766]

theorem deriv_lt_lem_14 (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, abelianHeightsDef_604, abelianHeightsDef_854, abelianHeightsDef_766]

theorem deriv_lt_lem_8 (i : Fin 5) : artin_galois_prop_of_ideal_lem_22 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [artin_galois_prop_of_ideal_lem_22, pderiv_X]

theorem matrix_linear_eq_lem_10974 (i : Fin 5) : D k (X i) = ![1, -(2 * X 1 ^ 2 * (2 * X 0 - 1)),
    X 1 * (X 2 ^ 2 - X 3) + X 1 * X 0 * (X 0 - 1), X 1 * (4 * (X 2 * X 3 - X 4)),
    X 1 * (6 * (X 2 * X 4 - X 3 ^ 2))] i := by
  fin_cases i
  · exact deriv_eq_lem_392 k
  · exact deriv_eq_lem_672 k
  · exact deriv_eq_lem_564 k
  · exact deriv_eq_lem_470 k
  · exact deriv_eq_lem_804 k

theorem matrix_linear_eq_zero_lem_614 (δ : Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : LinearRecurrenceStruct16 k) = 0 := by
  rw [← Nat.cast_ofNat (R := LinearRecurrenceStruct16 k)]
  exact δ.map_natCast _

theorem deriv_eq_lem_18 (δ : Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k)) : δ 2 = 0 := matrix_linear_eq_zero_lem_614 k δ 2
theorem core_arithmetic_le_lem_3474 (δ : Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k)) : δ 4 = 0 := matrix_linear_eq_zero_lem_614 k δ 4
theorem matrix_eq_zero_lem_198 (δ : Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k)) : δ 6 = 0 := matrix_linear_eq_zero_lem_614 k δ 6

end

noncomputable def matrixDef_658 (i : ℕ) : Matrix (Fin 3) (Fin 3) (LinearRecurrenceStruct16 ℚ) := (matrixDef_280 ℚ).map ((D ℚ)^[i])

theorem matrix_linear_eq_of_matrix_lem_162 (P Q : Matrix (Fin 3) (Fin 3) (LinearRecurrenceStruct16 ℚ)) :
    (P * Q).map (D ℚ) = P.map (D ℚ) * Q + P * Q.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_mem_of_matrix_lem_10 (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Matrix (Fin 3) (Fin 3) (LinearRecurrenceStruct16 ℚ)) :
    (∑ x ∈ s, F x).map (D ℚ) = ∑ x ∈ s, (F x).map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp [Matrix.sum_apply, map_sum]

theorem matrix_linear_eq_of_matrix_lem_744 (c : ℕ) (P : Matrix (Fin 3) (Fin 3) (LinearRecurrenceStruct16 ℚ)) :
    (c • P).map (D ℚ) = c • P.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

theorem matrix_sum_mem_lem_26 (i : ℕ) : (matrixDef_658 i).map (D ℚ) = matrixDef_658 (i + 1) := by
  refine Matrix.ext fun m k => ?_
  simp only [matrixDef_658, Matrix.map_apply, Function.iterate_succ_apply']

theorem sum_mem_lem_238 (n : ℕ) :
    matrixMatrixAbsDef_2 (n + 1) = ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, n.choose mvpolyPolyAbsDef_78.1 • (matrixDef_658 mvpolyPolyAbsDef_78.1 * matrixMatrixAbsDef_2 mvpolyPolyAbsDef_78.2) := by
  induction n with
  | zero =>
    refine Matrix.ext fun m k => ?_
    simp [matrixMatrixAbsDef_2, matrixDef_658, Matrix.one_apply, apply_ite (D ℚ)]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => matrixDef_658 i * matrixMatrixAbsDef_2 j) n]
    show (matrixMatrixAbsDef_2 (n + 1)).map (D ℚ) + matrixMatrixAbsDef_2 (n + 1) * matrixDef_280 ℚ = _
    rw [ih, sum_mem_of_matrix_lem_10, Finset.sum_mul]
    simp only [matrix_linear_eq_of_matrix_lem_744, matrix_linear_eq_of_matrix_lem_162, matrix_sum_mem_lem_26, smul_mul_assoc, matrixMatrixAbsDef_2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [mul_add, smul_add, Matrix.mul_assoc]
    abel

theorem matrix_linear_eq_lem_12366 (i j : ℕ) : ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) =
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have h0 := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h0
  have h := congrArg (fun t : ℕ => (t : ℚ)) h0
  push_cast at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem term (i j : ℕ) (x y : LinearRecurrenceStruct16 ℚ) :
    ((i + j).factorial : ℚ)⁻¹ • ((i + j).choose i • (x * y)) =
      ((i.factorial : ℚ)⁻¹ • x) * ((j.factorial : ℚ)⁻¹ • y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm, matrix_linear_eq_lem_12366]

theorem matrix_linear_eq_lem_9658 (n : ℕ) (z : LinearRecurrenceStruct16 ℚ) :
    (((n + 1).factorial : ℚ)⁻¹ • z) * ((n : LinearRecurrenceStruct16 ℚ) + 1) = ((n.factorial : ℚ)⁻¹) • z := by
  rw [show ((n : LinearRecurrenceStruct16 ℚ) + 1) = algebraMap ℚ (LinearRecurrenceStruct16 ℚ) (n + 1) by simp, mul_comm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem matrix_linear_prop_of_sum_lem_66 (k : Fin 3) (x : LinearRecurrenceStruct16 ℚ) :
    V ℚ k (D ℚ x) = D ℚ (V ℚ k x) + ∑ p : Fin 3, matrixDef_280 ℚ p k * V ℚ p x := by
  have ha : D ℚ (e ℚ x) - e ℚ (D ℚ x) = abelianHeightsDef_244 ℚ * h ℚ x := by
    have key : ⁅D ℚ, e ℚ⁆ = abelianHeightsDef_244 ℚ • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8, matrix_linear_eq_lem_10974, deriv_eq_lem_18, core_arithmetic_le_lem_3474, matrix_eq_zero_lem_198, abelianHeightsDef_244, abelianHeightsDef_204, abelianHeightsDef_498, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hb : D ℚ (h ℚ x) - h ℚ (D ℚ x) = -2 * abelianHeightsDef_204 ℚ * e ℚ x + 2 * abelianHeightsDef_244 ℚ * artin_galois_prop_of_ideal_lem_22 ℚ x := by
    have key : ⁅D ℚ, h ℚ⁆ = (-2 * abelianHeightsDef_204 ℚ) • e ℚ + (2 * abelianHeightsDef_244 ℚ) • artin_galois_prop_of_ideal_lem_22 ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8, matrix_linear_eq_lem_10974, deriv_eq_lem_18, core_arithmetic_le_lem_3474, matrix_eq_zero_lem_198, abelianHeightsDef_244, abelianHeightsDef_204, abelianHeightsDef_498, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hc : D ℚ (artin_galois_prop_of_ideal_lem_22 ℚ x) - artin_galois_prop_of_ideal_lem_22 ℚ (D ℚ x) = -(abelianHeightsDef_204 ℚ * h ℚ x) := by
    have key : ⁅D ℚ, artin_galois_prop_of_ideal_lem_22 ℚ⁆ = (-(abelianHeightsDef_204 ℚ)) • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8, matrix_linear_eq_lem_10974, deriv_eq_lem_18, core_arithmetic_le_lem_3474, matrix_eq_zero_lem_198, abelianHeightsDef_244, abelianHeightsDef_204, abelianHeightsDef_498, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  fin_cases k <;> simp [V, matrixDef_280, matrixDef_336, Fin.sum_univ_three]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination -hc

theorem sum_mem_lem_1532 (b : LinearRecurrenceStruct16 ℚ) (n : ℕ) : ∀ k : Fin 3, V ℚ k ((D ℚ)^[n] b) =
    ∑ m : Fin 3, ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n,
      n.choose mvpolyPolyAbsDef_78.1 • (matrixMatrixAbsDef_2 mvpolyPolyAbsDef_78.1 m k * (D ℚ)^[mvpolyPolyAbsDef_78.2] (V ℚ m b)) := by
  induction n with
  | zero =>
    intro k
    simp [matrixMatrixAbsDef_2, Matrix.one_apply]
  | succ n ih =>
    intro k
    have hp : ∀ m : Fin 3, ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal (n + 1),
        (n + 1).choose mvpolyPolyAbsDef_78.1 • (matrixMatrixAbsDef_2 mvpolyPolyAbsDef_78.1 m k * (D ℚ)^[mvpolyPolyAbsDef_78.2] (V ℚ m b)) =
        ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, n.choose mvpolyPolyAbsDef_78.1 • (matrixMatrixAbsDef_2 mvpolyPolyAbsDef_78.1 m k * (D ℚ)^[mvpolyPolyAbsDef_78.2 + 1] (V ℚ m b)) +
        ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal n, n.choose mvpolyPolyAbsDef_78.2 • (matrixMatrixAbsDef_2 (mvpolyPolyAbsDef_78.1 + 1) m k * (D ℚ)^[mvpolyPolyAbsDef_78.2] (V ℚ m b)) :=
      fun m => sum_antidiagonal_choose_succ_nsmul
        (fun i j => matrixMatrixAbsDef_2 i m k * (D ℚ)^[j] (V ℚ m b)) n
    rw [Finset.sum_congr rfl fun m _ => hp m, Function.iterate_succ_apply', matrix_linear_prop_of_sum_lem_66, ih]
    simp only [ih, Fin.sum_univ_three, map_add, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [matrixMatrixAbsDef_2, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Function.iterate_succ_apply', nsmul_eq_mul]
    ring

end AbelianHeightsNs446.M.MatrixLinearNs1122

namespace AbelianHeightsNs446.M

open MvPolynomial AbelianHeightsNs446 Finset AbelianHeightsNs446.M.MatrixLinearNs1122

theorem core_arithmetic_eq_lem_20048 : IsComplexAnalyticLtPred := by
  intro k _ b
  have key : ⁅D k, e k⁆ = abelianHeightsDef_244 k • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8, matrix_linear_eq_lem_10974, deriv_eq_lem_18, core_arithmetic_le_lem_3474, matrix_eq_zero_lem_198, abelianHeightsDef_244, abelianHeightsDef_204, abelianHeightsDef_498, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem matrix_linear_eq_lem_6112 : IsComplexAnalyticExistsPred36 := by
  intro k _ b
  have key : ⁅D k, h k⁆ = (-2 * abelianHeightsDef_204 k) • e k + (2 * abelianHeightsDef_244 k) • artin_galois_prop_of_ideal_lem_22 k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8, matrix_linear_eq_lem_10974, deriv_eq_lem_18, core_arithmetic_le_lem_3474, matrix_eq_zero_lem_198, abelianHeightsDef_244, abelianHeightsDef_204, abelianHeightsDef_498, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem matrix_linear_eq_lem_10896 : IsDetExistsPred18 := by
  intro k _ b
  have key : ⁅D k, artin_galois_prop_of_ideal_lem_22 k⁆ = (-(abelianHeightsDef_204 k)) • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [matrix_linear_eq_lem_7378, deriv_lt_lem_14, deriv_lt_lem_8, matrix_linear_eq_lem_10974, deriv_eq_lem_18, core_arithmetic_le_lem_3474, matrix_eq_zero_lem_198, abelianHeightsDef_244, abelianHeightsDef_204, abelianHeightsDef_498, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem matrix_det_eq_lem_156 : IsDetExistsPred30 := by
  intro k _
  simp only [matrixDef_416, V, matrixDef_650, Matrix.det_fin_three, Matrix.of_apply]
  simp [matrix_linear_eq_lem_5408, deriv_lt_lem_6, deriv_lt_lem, MatrixLinearNs90]
  ring

theorem matrix_linear_eq_lem_7064 : IsDetExistsPred4 := by
  intro k _
  have hl := deriv_eq_lem_392 k
  have ha := deriv_eq_lem_672 k
  simp only [abelianHeightsDef_526, map_sub, Derivation.leibniz, smul_eq_mul, hl, ha]
  have h2 : D k (2 : LinearRecurrenceStruct16 k) = 0 := by
    have := (D k).map_natCast 2
    simpa using this
  have h1 : D k (1 : LinearRecurrenceStruct16 k) = 0 := (D k).map_one_eq_zero
  rw [h2, h1]
  ring

theorem matrix_deriv_coeff_eq_lem_6 : IsDerivEqPred12 := by
  unfold IsDerivEqPred12
  refine Matrix.ext fun m k => PowerSeries.ext fun j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, ArtinGaloisNs2456, Matrix.of_apply, coeffDef_10,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add, map_sum,
    PowerSeries.coeff_mul_C, matrixMatrixAbsDef_2]
  rw [matrix_linear_eq_lem_9658]
  simp only [Derivation.map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, smul_add,
    Finset.smul_sum, smul_mul_assoc]

theorem matrix_deriv_coeff_eq_lem_2 : IsDerivEqPred2 := by
  unfold IsDerivEqPred2
  refine Matrix.ext fun m k => PowerSeries.ext fun n => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [ArtinGaloisNs2456, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, matrixAbsDef_14,
    Matrix.map_apply]
  rw [matrix_linear_eq_lem_9658, sum_mem_lem_238]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, matrixDef_658,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  obtain ⟨i, j⟩ := mvpolyPolyAbsDef_78
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem matrix_coeff_eq_lem_12 : IsSumEqPred32 := by
  intro k b
  refine PowerSeries.ext fun n => ?_
  simp only [coeffDef_10, matrixAbsDef_14, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, ArtinGaloisNs2456,
    Matrix.of_apply, Derivation.map_smul]
  rw [sum_mem_lem_1532 b n k]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  obtain ⟨i, j⟩ := mvpolyPolyAbsDef_78
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem mvpoly_poly_matrix_eq_lem_44 : IsCoeffEqZeroPred8 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ArtinGaloisNs2456, matrixMatrixAbsDef_2]
  · simp [ArtinGaloisNs2456, matrixMatrixAbsDef_2, matrixDef_280, matrixDef_336]
  · simp [ArtinGaloisNs2456, matrixMatrixAbsDef_2, matrixDef_280, matrixDef_336, Matrix.mul_apply, Fin.sum_univ_three]
    rw [MvPolynomial.smul_eq_C_mul]
    have : (C (2⁻¹ : ℚ) : LinearRecurrenceStruct16 ℚ) * 2 = 1 := by
      rw [show (2 : LinearRecurrenceStruct16 ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (abelianHeightsDef_204 ℚ ^ 2) * this

theorem matrix_linear_eq_lem_2790 : MatrixLinearNs328 :=
  ⟨core_arithmetic_eq_lem_20048, matrix_linear_eq_lem_6112, matrix_linear_eq_lem_10896, matrix_det_eq_lem_156, matrix_linear_eq_lem_7064, matrix_deriv_coeff_eq_lem_6, matrix_deriv_coeff_eq_lem_2, matrix_coeff_eq_lem_12,
    mvpoly_poly_matrix_eq_lem_44⟩

end AbelianHeightsNs446.M
