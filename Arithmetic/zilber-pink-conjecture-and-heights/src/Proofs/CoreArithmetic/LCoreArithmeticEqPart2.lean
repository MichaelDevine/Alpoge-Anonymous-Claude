import Proofs.MatrixLinear.LSubmoduleIffPred56
import Proofs.CoreArithmetic.LPolyCoeffNat
import Proofs.CoreArithmetic.LCoreArithmeticIffPart2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y u v w : Fin n → ℝ}

theorem core_arithmetic_eq_lem_10036 (e : ad L ℝ u *ᵥ v = w) : ad L ℂ (mvpoly_poly_eq_lem_10 u) * ad L ℂ (mvpoly_poly_eq_lem_10 v) - ad L ℂ (mvpoly_poly_eq_lem_10 v) * ad L ℂ (mvpoly_poly_eq_lem_10 u) = ad L ℂ (mvpoly_poly_eq_lem_10 w) := by
  rw [← matrix_linear_eq_lem_4996, ← e, matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400 u]
theorem core_arithmetic_eq_zero_lem_214 (e : ad L ℝ u *ᵥ v = -w) : ad L ℂ (mvpoly_poly_eq_lem_10 u) * ad L ℂ (mvpoly_poly_eq_lem_10 v) - ad L ℂ (mvpoly_poly_eq_lem_10 v) * ad L ℂ (mvpoly_poly_eq_lem_10 u) = -ad L ℂ (mvpoly_poly_eq_lem_10 w) := by
  rw [core_arithmetic_eq_lem_10036 e, ← matrix_linear_eq_lem_11984]; exact congrArg _ (funext fun _ => ofReal_neg _)
theorem core_arithmetic_eq_zero_lem_934 (e : ad L ℝ u *ᵥ v = 0) : Commute (ad L ℂ (mvpoly_poly_eq_lem_10 u)) (ad L ℂ (mvpoly_poly_eq_lem_10 v)) := sub_eq_zero.1 ((core_arithmetic_eq_lem_10036 e).trans sum_eq_zero_lem_176)
theorem core_arithmetic_eq_zero_lem_938 (h : y ∈ matrix_linear_nonempty_lem_12 L) (a b : Fin n → ℂ) : (ad L ℂ a * (ad L ℂ a * ad L ℂ b)).trace = 0 := by
  have i := (det_ne_zero_lem_14 (R := ℂ) h).isUnit
  have e : (ad L ℂ a * (ad L ℂ a * ad L ℂ b))ᵀ * matrix_linear_mem_lem_2370 L ℂ = -(matrix_linear_mem_lem_2370 L ℂ * (ad L ℂ b * ad L ℂ a * ad L ℂ a)) := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad L ℂ b)ᵀ * (ad L ℂ a)ᵀ * matrix_eq_zero_lem_202 a - (ad L ℂ b)ᵀ * matrix_eq_zero_lem_202 a * ad L ℂ a +
      matrix_eq_zero_lem_202 b * ad L ℂ a * ad L ℂ a
  have := congrArg (fun M => (M * (matrix_linear_mem_lem_2370 L ℂ)⁻¹).trace) e
  simp only [mul_nonsing_inv_cancel_right _ _ i, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm _ (matrix_linear_mem_lem_2370 L ℂ)⁻¹, nonsing_inv_mul_cancel_left _ _ i, mul_assoc, trace_mul_comm (ad L ℂ b), mul_assoc] at this
  exact CharZero.eq_neg_self_iff.1 this
theorem core_arithmetic_eq_of_matrix_lem_552 {X Y K : Matrix (Fin n) (Fin n) ℂ} (e : Yᴴ * K = -(K * X)) : (matrixLinearDef_1088 Y)ᴴ * K = K * matrixLinearDef_1088 (-X) := by
  simp only [matrixLinearDef_1088, pow_two, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, star_inv₀, star_ofNat]
  linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) e + (2 : ℂ)⁻¹ • (Yᴴ * e - e * X)
theorem matrix_eq_lem_486 (u : Fin n → ℝ) : (ad L ℂ (mvpoly_poly_eq_lem_10 u))ᴴ * matrix_linear_mem_lem_2370 L ℂ = -(matrix_linear_mem_lem_2370 L ℂ * ad L ℂ (mvpoly_poly_eq_lem_10 u)) := by
  rw [← matrix_linear_eq_lem_290, matrix_eq_lem_400]
  exact congrArg (· * _) (Matrix.ext fun _ _ => conj_ofReal _)

theorem core_arithmetic_eq_lem_22986 : Lie.MatrixLinearNs2598 := by
  rintro n L y h b - s t c ⟨f1, f2, linear_recurrence_eq_lem_228, -⟩ B hB
  simp only [Lie.matrix_linear_le_of_matrix_lem_2] at linear_recurrence_eq_lem_228
  have combinatoricsGraphDef_306 : ∀ a, ad L ℝ y *ᵥ ad L ℝ y *ᵥ c a = -c a := fun a => matrix_linear_iff_lem_1210.1 (core_arithmetic_iff_lem_818.1 (f2 a).2.2.1)
  have val_lt_lem_128 : ∀ a b, a ≠ b → ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    rw [matrix_eq_lem_1910 y, mulVec_neg, (linear_recurrence_eq_lem_228 a b d).2, neg_zero]
  have core_arithmetic_eq_lem_9840 : ∀ a b, a ≠ b → ad L ℝ (ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    have := matrix_linear_eq_lem_128 (L := L) y (c a) (ad L ℝ y *ᵥ c b)
    rwa [val_lt_lem_128 a b d, combinatoricsGraphDef_306, mulVec_neg, (linear_recurrence_eq_lem_228 a b d).1, mulVec_zero, neg_zero, add_zero, eq_comm] at this
  have IsNormNormLePred : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ c a = -(ad L ℝ y *ᵥ c a) := fun a => by
    rw [matrix_eq_lem_1910, matrix_eq_lem_1910 y, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f2 a).2.2.2]
  have polynomial_rings_le_lem_1506 : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c a = c a := fun a => by
    rw [matrix_linear_eq_lem_128, IsNormNormLePred, matrix_eq_lem_1910 _ y, matrix_linear_eq_lem_128 y (c a), matrix_linear_eq_zero_lem_986, mulVec_neg, combinatoricsGraphDef_306, mulVec_neg, matrix_linear_eq_zero_lem_986]
    simp [sum_eq_zero_lem_176]
  have tr : ∀ a, (ad L ℂ (mvpoly_poly_eq_lem_10 y) * ad L ℂ (mvpoly_poly_eq_lem_10 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace = (c a ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ c a : ℝ) := fun a => by
    have linear_recurrence_eq_lem_486 := matrix_eq_lem_1636 (L := L) (c a) y (ad L ℝ y *ᵥ c a)
    rw [matrix_eq_lem_1910 (c a) y, neg_dotProduct, neg_inj, matrix_eq_lem_1636, combinatoricsGraphDef_306, mulVec_neg, dotProduct_neg, neg_neg, matrix_linear_eq_lem_12614 y] at linear_recurrence_eq_lem_486
    rw [linear_recurrence_eq_lem_486]
    generalize ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a = k
    simp [matrix_eq_lem_400, trace, mul_apply]
  have g := (MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 hB).isUnit
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := sum_mem_of_matrix_lem_32 (H := IsPolyCoeffNatDegNeZeroPred L (mvpoly_poly_eq_lem_10 y)) (X := fun a => ad L ℂ (mvpoly_poly_eq_lem_10 (c a)) - I • ad L ℂ (mvpoly_poly_eq_lem_10 (ad L ℝ y *ᵥ c a)))
    (Y := fun a => ad L ℂ (mvpoly_poly_eq_lem_10 (c a)) + I • ad L ℂ (mvpoly_poly_eq_lem_10 (ad L ℝ y *ᵥ c a)))
    (h := fun a => (2 * I) • ad L ℂ (mvpoly_poly_eq_lem_10 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))) (core_arithmetic_eq_lem_23454 h)
    ((MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_lem_8126 hB).symm.trans (by rw [coreArithmeticDef_2384, core_arithmetic_eq_lem_12116, IsPolyCoeffNatDegNeZeroPred, matrix_eq_lem_400, pow_two]; rfl))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ g])
    (fun a => matrix_linear_iff_lem_398.2 (by
      rw [IsPolyCoeffNatDegNeZeroPred]
      linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        I • core_arithmetic_eq_lem_10036 (L := L) (u := y) (v := c a) rfl - (I * I) • core_arithmetic_eq_zero_lem_214 (combinatoricsGraphDef_306 a) + I_mul_I • ad L ℂ (mvpoly_poly_eq_lem_10 (c a))))
    (fun a => matrix_linear_iff_lem_398.2 (by
      rw [IsPolyCoeffNatDegNeZeroPred]
      linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        -(I • core_arithmetic_eq_lem_10036 (L := L) (u := y) (v := c a) rfl) - (I * I) • core_arithmetic_eq_zero_lem_214 (combinatoricsGraphDef_306 a) + I_mul_I • ad L ℂ (mvpoly_poly_eq_lem_10 (c a))))
    (fun a => by
      constructor
      · linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • core_arithmetic_eq_lem_10036 (L := L) (u := c a) (v := ad L ℝ y *ᵥ c a) rfl
      · linear_combination (norm := (simp only [coreArithmeticDef_1290, coreArithmeticDef_2384, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • core_arithmetic_eq_zero_lem_214 (IsNormNormLePred a) + (2 * I * I) • core_arithmetic_eq_lem_10036 (polynomial_rings_le_lem_1506 a) + (2 * I_mul_I) • ad L ℂ (mvpoly_poly_eq_lem_10 (c a)))
    fun a b d => by
      have witt_subspace_eq_lem_336 := core_arithmetic_eq_zero_lem_934 (linear_recurrence_eq_lem_228 a b d).1
      have core_arithmetic_exists_lem_182 := (core_arithmetic_eq_zero_lem_934 (val_lt_lem_128 a b d)).smul_right I
      have matrix_linear_ne_zero_lem_334 := (core_arithmetic_eq_zero_lem_934 (val_lt_lem_128 b a d.symm)).symm.smul_left I
      have core_arithmetic_exists_lem_1208 := ((core_arithmetic_eq_zero_lem_934 (core_arithmetic_eq_lem_9840 a b d)).smul_left I).smul_right I
      exact ⟨(witt_subspace_eq_lem_336.sub_left matrix_linear_ne_zero_lem_334).sub_right (core_arithmetic_exists_lem_182.sub_left core_arithmetic_exists_lem_1208), (witt_subspace_eq_lem_336.add_left matrix_linear_ne_zero_lem_334).add_right (core_arithmetic_exists_lem_182.add_left core_arithmetic_exists_lem_1208),
        (witt_subspace_eq_lem_336.sub_left matrix_linear_ne_zero_lem_334).add_right (core_arithmetic_exists_lem_182.sub_left core_arithmetic_exists_lem_1208)⟩
  have linear_recurrence_eq_lem_320 : ∀ a, c a ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ c a = k a := fun a => ofReal_injective (by
    rw [ofReal_natCast, ← linear_recurrence_eq_lem_486, ← tr]
    simp only [coreArithmeticDef_2384, IsPolyCoeffNatDegNeZeroPred, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, trace_smul, trace_sub, core_arithmetic_eq_zero_lem_938 h, smul_eq_mul]
    linear_combination (ad L ℂ (mvpoly_poly_eq_lem_10 y) * ad L ℂ (mvpoly_poly_eq_lem_10 (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace * I_mul_I)
  have cs : ∀ f : Fin s → Fin n → ℝ, ∑ a, (t a : ℂ) • ad L ℂ (mvpoly_poly_eq_lem_10 (f a)) = ad L ℂ (mvpoly_poly_eq_lem_10 (∑ a, t a • f a)) := fun f => by
    simp only [← matrix_linear_eq_zero_lem_1314, ← sum_mem_lem_2116]
    exact congrArg _ (funext fun i => by simp [mvpoly_poly_eq_lem_10])
  replace linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_500 (fun a => t a) univ
  simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, smul_comm _ I, ← smul_sum, cs, ← mulVec_smul,
    ← mulVec_sum, ← f1] at linear_recurrence_eq_lem_500
  have e : Lie.matrixDef_140 L (Lie.IsMvpolyPolyMvpolyLePred2 L y b) = matrixLinearDef_1088 (ad L ℂ (mvpoly_poly_eq_lem_10 b) + I • ad L ℂ (mvpoly_poly_eq_lem_10 (ad L ℝ y *ᵥ b))) := by
    rw [← matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_lem_7480]; rfl
  simp only [linear_recurrence_eq_lem_320, Real.rpow_natCast]
  push_cast
  rw [e, ← linear_recurrence_eq_lem_500, mul_comm, ← det_mul, conjTranspose_mul, Matrix.mul_assoc (of B)ᴴ (matrixLinearDef_1088 _)ᴴ,
    core_arithmetic_eq_of_matrix_lem_552 (X := ad L ℂ (mvpoly_poly_eq_lem_10 b) - I • ad L ℂ (mvpoly_poly_eq_lem_10 (ad L ℝ y *ᵥ b))) (by
      rw [conjTranspose_add, conjTranspose_smul, add_mul, smul_mul_assoc, matrix_eq_lem_486, matrix_eq_lem_486, mul_sub, mul_smul_comm, star_def, conj_I]
      module), Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹, mul_nonsing_inv_cancel_left _ _ g]
  simp only [Matrix.mul_assoc]

end PureShimura.L
