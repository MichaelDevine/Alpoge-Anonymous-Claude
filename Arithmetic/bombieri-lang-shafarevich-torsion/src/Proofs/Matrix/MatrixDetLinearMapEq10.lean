import Proofs.Measure.MeasurableMeasureIntegrable23

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_4746
variable {n : ℕ}

theorem aux_sym_5420 (X : E n →L[ℝ] E n) (w : E n) : aux_sym_19 X w = (1 / 2 : ℝ) • (X w + I • X (I • w)) := rfl

theorem aux_sym_10448 {A : E n →L[ℝ] E n} (h : auxDef_5531 A) (c : ℂ) (w : E n) : A (c • w) = c • A w := by
  have e : ∀ y : E n, c • y = c.re • y + c.im • I • y := fun y => by
    conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
    rfl
  rw [e, map_add, map_smul, map_smul, h, ← e]

theorem aux_sym_192 {A : E n →L[ℝ] E n} (h : auxDef_5531 A) (w : E n) : A w = aux_sym_211 A *ᵥ w := by
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_lhs => rw [e, map_sum]
  simp [aux_sym_10448 h, aux_sym_211, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem aux_decl_179 {A : E n →L[ℝ] E n} (h : auxDef_5531 A) : A.det = ‖(aux_sym_211 A).det‖ ^ 2 := by
  have e : (A : E n →ₗ[ℝ] E n) = (toLin' (aux_sym_211 A)).restrictScalars ℝ := LinearMap.ext fun w => aux_sym_192 h w
  rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, normSq_eq_norm_sq]

theorem aux_sym_9735 {A : E n →L[ℝ] E n} (h : auxDef_5531 A) (B : E n →L[ℝ] E n) : aux_sym_211 (A ∘L B) = aux_sym_211 A * aux_sym_211 B :=
  Matrix.ext fun i j => congrFun (aux_sym_192 h (B (Pi.single j 1))) i

theorem aux_sym_7769 (J : aux_sym_5046 n) : (J.map (starRingEnd ℂ)).det = starRingEnd ℂ J.det := ((starRingEnd ℂ).map_det J).symm

theorem aux_sym_1771 (J : aux_sym_5046 n) : (J.map (starRingEnd ℂ))ᴴ = Jᵀ := by
  ext i j
  simp

def aux_decl_78 (J : aux_sym_5046 n) : E n →L[ℝ] E n := (LinearMap.toContinuousLinearMap (toLin' J)).restrictScalars ℝ
theorem aux_eq_lem_6418 (J : aux_sym_5046 n) (w : E n) : aux_decl_78 J w = J *ᵥ w := rfl
theorem aux_lem_13798 (J : aux_sym_5046 n) : auxDef_5531 (aux_decl_78 J) := fun y => mulVec_smul J I y
theorem aux_eq_lem_16552 (J : aux_sym_5046 n) : aux_sym_211 (aux_decl_78 J) = J := by
  ext i j
  simp [aux_sym_211, aux_eq_lem_6418]
theorem aux_lem_3661 {J K : aux_sym_5046 n} (h : J * K = 1) : aux_decl_78 J ∘L aux_decl_78 K = .id ℝ _ := ContinuousLinearMap.ext fun w => by
  show J *ᵥ K *ᵥ w = w
  rw [mulVec_mulVec, h, one_mulVec]

open scoped MatrixOrder in
theorem aux_sym_638 {g : aux_sym_5046 n} (h : g.PosDef) : ∃ B : aux_sym_5046 n, g = Bᴴ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg

end aux_sym_4746
open aux_sym_4746

theorem aux_lem_11630 : detComplexNormDef := by
  intro n
  refine ⟨fun A h => ⟨aux_decl_179 h, aux_sym_192 h, aux_sym_9735 h, fun X => ⟨?_, ?_⟩, ?_, fun g => ⟨fun B => ?_, fun w => ?_, ?_, fun p d => ?_⟩⟩,
    fun g p => ?_, fun a X Y => ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    show aux_sym_19 _ w = A (aux_sym_19 X w)
    rw [aux_sym_5420, aux_sym_5420, A.map_smul, A.map_add, h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    show aux_sym_19 _ w = aux_sym_19 X (A w)
    rw [aux_sym_5420, aux_sym_5420, ← h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [aux_sym_5420, h, smul_smul, I_mul_I]
    simp
  · simp only [pull, aux_sym_9735 h, transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
  · have e : star (aux_sym_211 A *ᵥ w) = (aux_sym_211 A).map (starRingEnd ℂ) *ᵥ star w := by
      ext i
      simp [mulVec, dotProduct]
    rw [auxDef_9734, auxDef_9734, pull, aux_sym_192 h, e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · rw [pull, det_mul, det_mul, det_transpose, aux_sym_7769, aux_decl_179 h, ← normSq_eq_norm_sq, ← mul_conj]
    ring
  · rw [pull, ← aux_sym_1771]
    refine p.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => d ?_)))
    rw [aux_sym_7769, map_eq_zero] at e
    rw [aux_decl_179 h, e, norm_zero, zero_pow two_ne_zero]
  · have d := p.det_pos
    obtain ⟨B, rfl⟩ := aux_sym_638 p
    have d0 : (B.map (starRingEnd ℂ)).det ≠ 0 := fun e => by
      rw [aux_sym_7769, map_eq_zero] at e
      rw [det_mul, e, mul_zero] at d
      exact d.ne rfl
    have u := isUnit_iff_ne_zero.2 d0
    refine ⟨(Complex.pos_iff.1 d).1, Complex.ext rfl (Complex.pos_iff.1 d).2.symm, aux_decl_78 (B.map (starRingEnd ℂ)), aux_decl_78 (B.map (starRingEnd ℂ))⁻¹,
      aux_lem_13798 _, aux_lem_13798 _, aux_lem_3661 (mul_nonsing_inv _ u), aux_lem_3661 (nonsing_inv_mul _ u), ?_, ?_⟩
    · rw [aux_decl_179 (aux_lem_13798 _), aux_eq_lem_16552]
      exact pow_pos (norm_pos_iff.2 d0) 2
    · rw [pull, aux_eq_lem_16552, Matrix.mul_one]
      congr 1
      ext i j
      simp
  · refine ContinuousLinearMap.ext fun w => ?_
    show aux_sym_19 _ w = a • aux_sym_19 X w + aux_sym_19 Y w
    rw [aux_sym_5420, aux_sym_5420, aux_sym_5420]
    ext i
    simp only [_root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
    ring
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [aux_sym_5420, aux_sym_5420, aux_sym_5420, smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
    push_cast
    linear_combination (-4⁻¹ * X w i) * I_mul_I

end aux_sym_7646.aux_sym_8701
