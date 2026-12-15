import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs1222
variable {n : ℕ}

theorem matrix_linear_eq_lem_6810 (X : E n →L[ℝ] E n) (w : E n) : norm_sum_le_lem X w = (1 / 2 : ℝ) • (X w + I • X (I • w)) := rfl

theorem matrix_linear_le_lem_2338 {A : E n →L[ℝ] E n} (h : IsConvexMeasureEqPred100 A) (c : ℂ) (w : E n) : A (c • w) = c • A w := by
  have e : ∀ y : E n, c • y = c.re • y + c.im • I • y := fun y => by
    conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
    rfl
  rw [e, map_add, map_smul, map_smul, h, ← e]

theorem matrix_linear_eq_lem_120 {A : E n →L[ℝ] E n} (h : IsConvexMeasureEqPred100 A) (w : E n) : A w = matrix_linear_eq_lem_128 A *ᵥ w := by
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_lhs => rw [e, map_sum]
  simp [matrix_linear_le_lem_2338 h, matrix_linear_eq_lem_128, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem matrix_det_sum_eq_lem {A : E n →L[ℝ] E n} (h : IsConvexMeasureEqPred100 A) : A.det = ‖(matrix_linear_eq_lem_128 A).det‖ ^ 2 := by
  have e : (A : E n →ₗ[ℝ] E n) = (toLin' (matrix_linear_eq_lem_128 A)).restrictScalars ℝ := LinearMap.ext fun w => matrix_linear_eq_lem_120 h w
  rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, normSq_eq_norm_sq]

theorem matrix_linear_ne_zero_lem_760 {A : E n →L[ℝ] E n} (h : IsConvexMeasureEqPred100 A) (B : E n →L[ℝ] E n) : matrix_linear_eq_lem_128 (A ∘L B) = matrix_linear_eq_lem_128 A * matrix_linear_eq_lem_128 B :=
  Matrix.ext fun i j => congrFun (matrix_linear_eq_lem_120 h (B (Pi.single j 1))) i

theorem supp_coeff_eq_lem_16 (J : CoreArithmeticNs1920 n) : (J.map (starRingEnd ℂ)).det = starRingEnd ℂ J.det := ((starRingEnd ℂ).map_det J).symm

theorem matrix_linear_le_lem_368 (J : CoreArithmeticNs1920 n) : (J.map (starRingEnd ℂ))ᴴ = Jᵀ := by
  ext i j
  simp

def witt_subspace_eq_lem_6 (J : CoreArithmeticNs1920 n) : E n →L[ℝ] E n := (LinearMap.toContinuousLinearMap (toLin' J)).restrictScalars ℝ
theorem matrix_linear_eq_lem_5420 (J : CoreArithmeticNs1920 n) (w : E n) : witt_subspace_eq_lem_6 J w = J *ᵥ w := rfl
theorem matrix_linear_eq_lem_5812 (J : CoreArithmeticNs1920 n) : IsConvexMeasureEqPred100 (witt_subspace_eq_lem_6 J) := fun y => mulVec_smul J I y
theorem matrix_linear_eq_lem_14066 (J : CoreArithmeticNs1920 n) : matrix_linear_eq_lem_128 (witt_subspace_eq_lem_6 J) = J := by
  ext i j
  simp [matrix_linear_eq_lem_128, matrix_linear_eq_lem_5420]
theorem cont_matrix_exists_lem {J K : CoreArithmeticNs1920 n} (h : J * K = 1) : witt_subspace_eq_lem_6 J ∘L witt_subspace_eq_lem_6 K = .id ℝ _ := ContinuousLinearMap.ext fun w => by
  show J *ᵥ K *ᵥ w = w
  rw [mulVec_mulVec, h, one_mulVec]

open scoped MatrixOrder in
theorem IsMvpolyPolyCoeffNeZeroPred {g : CoreArithmeticNs1920 n} (h : g.PosDef) : ∃ B : CoreArithmeticNs1920 n, g = Bᴴ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg

end MatrixLinearNs1222
open MatrixLinearNs1222

theorem cont_eq_lem_142 : IsDetNormNeZeroPred := by
  intro n
  refine ⟨fun A h => ⟨matrix_det_sum_eq_lem h, matrix_linear_eq_lem_120 h, matrix_linear_ne_zero_lem_760 h, fun X => ⟨?_, ?_⟩, ?_, fun g => ⟨fun B => ?_, fun w => ?_, ?_, fun p d => ?_⟩⟩,
    fun g p => ?_, fun a X Y => ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    show norm_sum_le_lem _ w = A (norm_sum_le_lem X w)
    rw [matrix_linear_eq_lem_6810, matrix_linear_eq_lem_6810, A.map_smul, A.map_add, h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    show norm_sum_le_lem _ w = norm_sum_le_lem X (A w)
    rw [matrix_linear_eq_lem_6810, matrix_linear_eq_lem_6810, ← h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [matrix_linear_eq_lem_6810, h, smul_smul, I_mul_I]
    simp
  · simp only [pull, matrix_linear_ne_zero_lem_760 h, transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
  · have e : star (matrix_linear_eq_lem_128 A *ᵥ w) = (matrix_linear_eq_lem_128 A).map (starRingEnd ℂ) *ᵥ star w := by
      ext i
      simp [mulVec, dotProduct]
    rw [convexMeasureDef_628, convexMeasureDef_628, pull, matrix_linear_eq_lem_120 h, e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · rw [pull, det_mul, det_mul, det_transpose, supp_coeff_eq_lem_16, matrix_det_sum_eq_lem h, ← normSq_eq_norm_sq, ← mul_conj]
    ring
  · rw [pull, ← matrix_linear_le_lem_368]
    refine p.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => d ?_)))
    rw [supp_coeff_eq_lem_16, map_eq_zero] at e
    rw [matrix_det_sum_eq_lem h, e, norm_zero, zero_pow two_ne_zero]
  · have d := p.det_pos
    obtain ⟨B, rfl⟩ := IsMvpolyPolyCoeffNeZeroPred p
    have d0 : (B.map (starRingEnd ℂ)).det ≠ 0 := fun e => by
      rw [supp_coeff_eq_lem_16, map_eq_zero] at e
      rw [det_mul, e, mul_zero] at d
      exact d.ne rfl
    have u := isUnit_iff_ne_zero.2 d0
    refine ⟨(Complex.pos_iff.1 d).1, Complex.ext rfl (Complex.pos_iff.1 d).2.symm, witt_subspace_eq_lem_6 (B.map (starRingEnd ℂ)), witt_subspace_eq_lem_6 (B.map (starRingEnd ℂ))⁻¹,
      matrix_linear_eq_lem_5812 _, matrix_linear_eq_lem_5812 _, cont_matrix_exists_lem (mul_nonsing_inv _ u), cont_matrix_exists_lem (nonsing_inv_mul _ u), ?_, ?_⟩
    · rw [matrix_det_sum_eq_lem (matrix_linear_eq_lem_5812 _), matrix_linear_eq_lem_14066]
      exact pow_pos (norm_pos_iff.2 d0) 2
    · rw [pull, matrix_linear_eq_lem_14066, Matrix.mul_one]
      congr 1
      ext i j
      simp
  · refine ContinuousLinearMap.ext fun w => ?_
    show norm_sum_le_lem _ w = a • norm_sum_le_lem X w + norm_sum_le_lem Y w
    rw [matrix_linear_eq_lem_6810, matrix_linear_eq_lem_6810, matrix_linear_eq_lem_6810]
    ext i
    simp only [_root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
    ring
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [matrix_linear_eq_lem_6810, matrix_linear_eq_lem_6810, matrix_linear_eq_lem_6810, smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
    push_cast
    linear_combination (-4⁻¹ * X w i) * I_mul_I

end ProjectiveVarieties.CoreArithmeticNs3214
