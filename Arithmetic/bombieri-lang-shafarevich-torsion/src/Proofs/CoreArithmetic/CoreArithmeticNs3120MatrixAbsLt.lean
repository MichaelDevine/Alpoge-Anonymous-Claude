import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.CoreArithmetic.CoreArithmeticNs3592MatrixEq460

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs3120
open Matrix Complex MatrixLinearNs2372.CoreArithmeticNs3592
variable {g : ℕ}

theorem matrix_abs_lt_lem_10 {σ : ArtinGaloisNs1088 g} (hσ : σ.IsSymm) : (matrixDef_106 σ)ᵀ = -(matrixDef_792 σ * J (Fin g) ℂ) := by
  ext i j
  rcases j with j | j <;>
    simp [matrixDef_106, matrixDef_792, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem matrix_abs_eq_zero_lem_6 {σ : ArtinGaloisNs1088 g} (hσ : σ.IsSymm) : (matrixDef_792 σ)ᵀ = -(J (Fin g) ℂ * matrixDef_106 σ) := by
  ext i j
  rcases i with i | i <;>
    simp [matrixDef_106, matrixDef_792, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem core_arithmetic_eq_zero_lem_718 {σ t : ArtinGaloisNs1088 g} (hσ : σ.IsSymm) (ht : t.IsSymm) :
    (matrixDef_106 σ * t * matrixDef_792 σ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * (matrixDef_106 σ * t * matrixDef_792 σ) = 0 := by
  rw [transpose_mul, transpose_mul, matrix_abs_lt_lem_10 hσ, matrix_abs_eq_zero_lem_6 hσ, ht.eq]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J_squared, Matrix.mul_one]
  abel

theorem core_arithmetic_eq_of_matrix_lem_710 {m n : Type} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem core_arithmetic_eq_lem_13194 {τ₀ : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g) {s : ArtinGaloisNs1088 g} (hs : s.IsSymm) : PolynomialRingsNs660 (matrixLinearDef_416 τ₀ s) := by
  have hτ : τ₀.IsSymm := h.1
  have hb : (IsPolynomialRingsExistsPred102 τ₀).IsSymm := hτ.map _
  have hs' : (s.map (starRingEnd ℂ)).IsSymm := hs.map _
  show (matrixLinearDef_416 τ₀ s)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * matrixLinearDef_416 τ₀ s = 0
  apply matrix_inj_eq_lem_20
  have e1 := core_arithmetic_eq_zero_lem_718 hb hs
  have e2 := core_arithmetic_eq_zero_lem_718 hτ hs'
  rw [← core_arithmetic_eq_lem_1248] at e2
  have hz : toC (0 : AbelianHeightsNs14 g ℝ) = 0 := by ext i j; simp [toC]
  rw [core_arithmetic_eq_lem_2430, matrix_eq_lem_460, matrix_eq_lem_460, core_arithmetic_eq_lem_19822, matrix_inj_abs_lt_lem, core_arithmetic_eq_lem_12742, hz, transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  have h_step_hyp_50370 : (IsMvpolyPolyMvpolyLePred2 τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * IsMvpolyPolyMvpolyLePred2 τ₀ s = 0 := e1
  calc _ = ((IsMvpolyPolyMvpolyLePred2 τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * IsMvpolyPolyMvpolyLePred2 τ₀ s) +
        (((IsMvpolyPolyMvpolyLePred2 τ₀ s).map (starRingEnd ℂ))ᵀ * J (Fin g) ℂ +
          J (Fin g) ℂ * (IsMvpolyPolyMvpolyLePred2 τ₀ s).map (starRingEnd ℂ)) := by abel
    _ = 0 := by rw [h_step_hyp_50370, e2, add_zero]

theorem core_arithmetic_eq_zero_lem_156 {τ₀ : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) : matrixLinearDef_416 τ₀ s ∈ norm_sum_le_lem τ₀ := by
  rw [norm_sum_le_lem, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  apply matrix_inj_eq_lem_20
  have hz : toC (0 : AbelianHeightsNs14 g ℝ) = 0 := by ext i j; simp [toC]
  have c1 := matrix_mem_lem_240 h s
  have c2 := matrix_eq_lem_1914 h s
  have matrix_linear_eq_lem_12938 : toC (artinGaloisDef_132 τ₀) * (IsMvpolyPolyMvpolyLePred2 τ₀ s).map (starRingEnd ℂ) = I • (IsMvpolyPolyMvpolyLePred2 τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c1
    simp only [Matrix.map_mul, core_arithmetic_eq_lem_7464, core_arithmetic_eq_of_matrix_lem_710] at this
    simpa using this
  have combinatoricsGraphDef_634 : (IsMvpolyPolyMvpolyLePred2 τ₀ s).map (starRingEnd ℂ) * toC (artinGaloisDef_132 τ₀) = (-I) • (IsMvpolyPolyMvpolyLePred2 τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c2
    simp only [Matrix.map_mul, core_arithmetic_eq_lem_7464, core_arithmetic_eq_of_matrix_lem_710] at this
    simpa using this
  rw [core_arithmetic_eq_lem_2430, matrix_eq_lem_460, matrix_eq_lem_460, core_arithmetic_eq_lem_12742, hz, Matrix.mul_add, Matrix.add_mul, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634]
  simp only [neg_smul]
  abel

theorem core_arithmetic_eq_zero_lem_284 {τ₀ : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ norm_sum_le_lem τ₀) :
    matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) * toC Y * matrixDef_106 τ₀ = 0 := by
  rw [norm_sum_le_lem, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hY
  have hc : toC (artinGaloisDef_132 τ₀) * toC Y = -(toC Y * toC (artinGaloisDef_132 τ₀)) := by
    rw [← matrix_eq_lem_460, ← matrix_eq_lem_460, eq_neg_iff_add_eq_zero, ← core_arithmetic_eq_lem_2430, hY]
    ext i j; simp [toC]
  have e1 : matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) * (toC (artinGaloisDef_132 τ₀) * toC Y) * matrixDef_106 τ₀ = I • (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) * toC Y * matrixDef_106 τ₀) := by
    rw [← Matrix.mul_assoc, core_arithmetic_eq_lem_5132 h]
    simp only [Matrix.smul_mul]
  have e2 : matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) * (toC (artinGaloisDef_132 τ₀) * toC Y) * matrixDef_106 τ₀ =
      -(I • (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) * toC Y * matrixDef_106 τ₀)) := by
    rw [hc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, core_arithmetic_mem_lem_620 h]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have matrix_linear_eq_lem_9940 : (2 * I) • (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) * toC Y * matrixDef_106 τ₀) = 0 := by
    rw [two_mul, add_smul]
    rw [e1] at e2
    rw [eq_neg_iff_add_eq_zero] at e2
    exact e2
  exact (smul_eq_zero.mp matrix_linear_eq_lem_9940).resolve_left (by simp [Complex.I_ne_zero])

theorem core_arithmetic_eq_lem_25038 {τ₀ : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ norm_sum_le_lem τ₀)
    (hS : PolynomialRingsNs660 Y) : ∃! s : ArtinGaloisNs1088 g, s.IsSymm ∧ matrixLinearDef_416 τ₀ s = Y := by
  have hτ : τ₀.IsSymm := h.1
  set y : Matrix (Fin g) (Fin g) ℝ := τ₀.map im with hy
  have diff_det_eq_of_matrix_lem_6 : IsUnit y.det := (h.2.det_pos).ne'.isUnit
  have h_step_hyp_27458 : y.IsSymm := hτ.map _
  set y' : ArtinGaloisNs1088 g := y.map ofReal with hy'
  set W : ArtinGaloisNs1088 g := (y⁻¹).map ofReal with hW
  have key : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have h_exp_norm_hyp : W * y' = 1 := by
    rw [hW, hy', ← key, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, Matrix.map_one _ ofReal_zero ofReal_one]
  have h_step_hyp_4652 : y' * W = 1 := by
    rw [hW, hy', ← key, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, Matrix.map_one _ ofReal_zero ofReal_one]
  have hsplit : matrixDef_106 τ₀ * W * matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) - matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * W * matrixDef_792 τ₀ = (2 * I) • 1 := split h
  have h_step_hyp_21172 : matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) * (toC Y * matrixDef_106 τ₀) = 0 := by
    rw [← Matrix.mul_assoc]; exact core_arithmetic_eq_zero_lem_284 h hY
  have h_step_hyp_18884 : matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * (W * (matrixDef_792 τ₀ * (toC Y * matrixDef_106 τ₀))) = -((2 * I) • (toC Y * matrixDef_106 τ₀)) := by
    have := congrArg (· * (toC Y * matrixDef_106 τ₀)) hsplit
    simp only [Matrix.sub_mul, Matrix.mul_assoc, h_step_hyp_21172, Matrix.mul_zero, zero_sub, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [← this, neg_neg]
  have h_eq_hyp_4784 : (toC Y)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * toC Y) := by
    have := congrArg toC hS
    rw [core_arithmetic_eq_lem_2430, matrix_eq_lem_460, matrix_eq_lem_460, core_arithmetic_eq_lem_19822, matrix_inj_abs_lt_lem] at this
    rw [eq_neg_iff_add_eq_zero, this]
    ext i j; simp [toC]
  have h_norm_le_hyp_174 : Wᵀ = W := by
    rw [hW, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv, h_step_hyp_27458.eq]
  have h_step_hyp_29554 : (matrixDef_792 τ₀ * toC Y * matrixDef_106 τ₀)ᵀ = matrixDef_792 τ₀ * toC Y * matrixDef_106 τ₀ := by
    rw [transpose_mul, transpose_mul, matrix_abs_lt_lem_10 hτ, matrix_abs_eq_zero_lem_6 hτ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have h_le_hyp_4674 : ∀ X : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ, J (Fin g) ℂ * (J (Fin g) ℂ * X) = -X := by
      intro X; rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (toC Y)ᵀ, h_eq_hyp_4784, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (J (Fin g) ℂ) (toC Y), h_le_hyp_4674, neg_neg]
  refine ⟨(1 / 4 : ℂ) • (W * (matrixDef_792 τ₀ * toC Y * matrixDef_106 τ₀) * W), ⟨?_, ?_⟩, ?_⟩
  · show (_)ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, h_norm_le_hyp_174, h_step_hyp_29554]
    simp only [Matrix.mul_assoc]
  · apply core_arithmetic_eq_lem_10610 h
    rw [core_arithmetic_eq_lem_12742, core_arithmetic_eq_lem_1248, Matrix.add_mul]
    simp only [IsMvpolyPolyMvpolyLePred2, Matrix.mul_assoc, core_arithmetic_eq_zero_lem_452, Matrix.mul_zero, add_zero]
    have h_le_hyp_10214 : matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) * matrixDef_106 τ₀ = (2 * I) • y' := matrix_eq_lem_1234 τ₀
    rw [h_le_hyp_10214]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, h_exp_norm_hyp, Matrix.mul_one, h_step_hyp_18884,
      smul_neg]
    rw [← neg_smul]
    have hc : -(2 * I * (1 / 4) * (2 * I)) = 1 := by
      ring_nf; rw [I_sq]; norm_num
    rw [hc, one_smul]
  · rintro s' ⟨-, hs'⟩
    have h_step_hyp_14074 : matrixDef_792 τ₀ * toC (matrixLinearDef_416 τ₀ s') * matrixDef_106 τ₀ = (4 : ℂ) • (y' * s' * y') := supp_sum_mem_lem_38 τ₀ s'
    rw [hs'] at h_step_hyp_14074
    rw [h_step_hyp_14074, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show W * (y' * s' * y') * W = W * y' * s' * (y' * W) by simp only [Matrix.mul_assoc], h_exp_norm_hyp, h_step_hyp_4652,
      Matrix.one_mul, Matrix.mul_one]
    norm_num

end MatrixLinearNs2372.CoreArithmeticNs3120
