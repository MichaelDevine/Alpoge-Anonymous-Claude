import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.CoreArithmetic.CoreArithmeticNs3592MatrixEq460

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs484
open Matrix Complex MatrixLinearNs2372.CoreArithmeticNs3592
open scoped ComplexOrder
variable {g : ℕ}

theorem matrix_linear_eq_of_matrix_lem_240 (A B : Matrix (Fin g) (Fin g) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem matrix_linear_eq_lem_7358 (A : AbelianHeightsNs14 g ℝ) : toC (-A) = -toC A := by
  ext i j
  simp [toC]

theorem matrix_linear_eq_lem_6984 (τ : ArtinGaloisNs1088 g) : (matrixDef_792 (IsPolynomialRingsExistsPred102 τ))ᴴ = (matrixDef_792 τ)ᵀ := by
  have h := matrix_abs_eq_zero_lem_14 (IsPolynomialRingsExistsPred102 τ)
  rw [core_arithmetic_eq_lem_14122] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
  rfl

theorem matrix_mem_lem_180 {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) : J (Fin g) ℂ * matrixDef_106 τ = -(matrixDef_792 τ)ᵀ := by
  simp [Matrix.J, matrixDef_106, matrixDef_792, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols, hτ.eq]

theorem matrix_linear_eq_lem_5106 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {X X' : AbelianHeightsNs14 g ℂ}
    (h₁ : X * matrixDef_106 τ = X' * matrixDef_106 τ) (h₂ : X * matrixDef_106 (IsPolynomialRingsExistsPred102 τ) = X' * matrixDef_106 (IsPolynomialRingsExistsPred102 τ)) : X = X' := by
  have hs := split h
  have key : ∀ Z : AbelianHeightsNs14 g ℂ, (2 * I) • Z = Z * matrixDef_106 τ * ((τ.map im)⁻¹).map ofReal * matrixDef_792 (IsPolynomialRingsExistsPred102 τ) -
      Z * matrixDef_106 (IsPolynomialRingsExistsPred102 τ) * ((τ.map im)⁻¹).map ofReal * matrixDef_792 τ := by
    intro Z
    have := congrArg (Z * ·) hs
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  have h_card_ne_zero_hyp_2 : (2 * I : ℂ) ≠ 0 := by simp
  apply smul_right_injective _ h_card_ne_zero_hyp_2
  simp only [key, h₁, h₂]


theorem matrix_linear_eq_lem_2116 {τ₀ : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) :
    toC (matrixMatrixDef_250 τ₀ * (1 - matrixLinearDef_416 τ₀ s * matrixLinearDef_416 τ₀ s)) * matrixDef_106 τ₀ =
      (I • (matrixDef_792 τ₀)ᵀ) * (1 - s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) * s *
        ((2 * I) • (τ₀.map im).map ofReal)) := by
  have hY : toC (matrixLinearDef_416 τ₀ s) = matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * s * matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) +
      matrixDef_106 τ₀ * s.map (starRingEnd ℂ) * matrixDef_792 τ₀ := by
    rw [core_arithmetic_eq_lem_12742, core_arithmetic_eq_lem_1248]
    rfl
  have h_step_hyp_47900 : toC (matrixLinearDef_416 τ₀ s) * matrixDef_106 τ₀ =
      matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * s * ((2 * I) • (τ₀.map im).map ofReal) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (matrixDef_106 τ₀ * _), core_arithmetic_eq_zero_lem_452, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc (matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * s), matrix_eq_lem_1234]
  have h_step_hyp_18884 : toC (matrixLinearDef_416 τ₀ s) * matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) =
      matrixDef_106 τ₀ * s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * s), core_arithmetic_eq_zero_lem_452, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (matrixDef_106 τ₀ * _), matrix_eq_lem_1864]
  have h_step_hyp_18690 : toC (matrixLinearDef_416 τ₀ s) * toC (matrixLinearDef_416 τ₀ s) * matrixDef_106 τ₀ = matrixDef_106 τ₀ * (s.map (starRingEnd ℂ) *
      (-((2 * I) • (τ₀.map im).map ofReal)) * s * ((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [Matrix.mul_assoc, h_step_hyp_47900, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_hyp_18884]
    simp only [Matrix.mul_assoc]
  have hq : toC (matrixMatrixDef_250 τ₀) = -(J (Fin g) ℂ * toC (artinGaloisDef_132 τ₀)) := by
    rw [matrixMatrixDef_250, matrix_linear_eq_lem_7358, matrix_eq_lem_460, matrix_inj_abs_lt_lem]
  rw [matrix_eq_lem_460, matrix_linear_eq_lem_13344, core_arithmetic_lt_lem_194, matrix_eq_lem_460, hq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h_step_hyp_18690,
    ← Matrix.mul_one (matrixDef_106 τ₀), Matrix.mul_assoc (matrixDef_106 τ₀) 1, Matrix.one_mul, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, core_arithmetic_mem_lem_620 h, Matrix.mul_smul, matrix_mem_lem_180 h.1]
  simp

theorem matrix_linear_eq_lem_3400 (τ₀ D : ArtinGaloisNs1088 g) :
    ((2 : ℂ) • ((matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀))ᴴ * D * matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) + ((matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀))ᴴ * D * matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀))ᵀ)) * matrixDef_106 τ₀ =
      (2 : ℂ) • ((matrixDef_792 τ₀)ᵀ * D * ((2 * I) • (τ₀.map im).map ofReal)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, matrix_linear_eq_lem_6984, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc _ (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀)), matrix_eq_lem_1234,
    Matrix.mul_assoc ((matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀))ᵀ), Matrix.mul_assoc Dᵀ, core_arithmetic_eq_zero_lem_452, Matrix.mul_zero, Matrix.mul_zero,
    add_zero]

theorem matrix_linear_eq_lem_9318 (W y t s : ArtinGaloisNs1088 g) (hW : W * y = 1) :
    I • (1 - t * -((2 * I) • y) * s * ((2 * I) • y)) =
      (2 : ℂ) • (((1 / 4 : ℂ) • W - t * y * s) * ((2 * I) • y)) := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, smul_smul, Matrix.mul_assoc, hW, smul_sub, sub_neg_eq_add, smul_add]
  have e1 : I * (2 * I * (2 * I)) = -(2 * (2 * I)) := by
    ring_nf
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]
    ring
  have e2 : (2 : ℂ) * (2 * I * (1 / 4)) = I := by ring
  rw [e1, e2, neg_smul, ← sub_eq_add_neg]

theorem matrix_linear_prop_lem_1254 {τ₀ : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g) {s : ArtinGaloisNs1088 g} (hs : s ∈ matrix_linear_eq_lem_10600 τ₀) :
    (matrixMatrixDef_250 τ₀ * (1 - matrixLinearDef_416 τ₀ s * matrixLinearDef_416 τ₀ s)).PosDef := by
  obtain ⟨hsym, hD⟩ := hs
  set D : ArtinGaloisNs1088 g := (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s
    with h_step_hyp_8568
  set H : AbelianHeightsNs14 g ℂ := (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀))ᴴ * D * matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) with hH
  have h_mem_hyp_1168 : ((τ₀.map im)⁻¹).map ofReal * (τ₀.map im).map ofReal = 1 := by
    rw [← matrix_linear_eq_of_matrix_lem_240, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit),
      Matrix.map_one _ ofReal_zero ofReal_one]
  have h_exp_le_hyp_142 : sᴴ = s.map (starRingEnd ℂ) := by
    rw [Matrix.conjTranspose, hsym.eq]
    rfl
  have h_eq_hyp_2992 : toC (matrixMatrixDef_250 τ₀ * (1 - matrixLinearDef_416 τ₀ s * matrixLinearDef_416 τ₀ s)) * matrixDef_106 τ₀ = ((2 : ℂ) • (H + Hᵀ)) * matrixDef_106 τ₀ := by
    rw [matrix_linear_eq_lem_2116 h, hH, matrix_linear_eq_lem_3400, h_step_hyp_8568, h_exp_le_hyp_142, Matrix.smul_mul, Matrix.mul_assoc (matrixDef_792 τ₀)ᵀ,
      ← Matrix.mul_smul, ← Matrix.mul_smul, matrix_linear_eq_lem_9318 _ _ _ _ h_mem_hyp_1168]
  have h_step_hyp_3686 : D.map (starRingEnd ℂ) = Dᵀ := by
    conv_rhs => rw [← (hD.1 : Dᴴ = D)]
    ext i j
    simp [Matrix.conjTranspose_apply]
  have h_ne_zero_hyp_124 : H.map (starRingEnd ℂ) = Hᵀ := by
    have hL : ((matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀))ᴴ).map (starRingEnd ℂ) = (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀))ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hL' := matrix_abs_eq_zero_lem_14 (IsPolynomialRingsExistsPred102 τ₀)
    rw [core_arithmetic_eq_lem_14122] at hL'
    rw [hH, Matrix.map_mul, Matrix.map_mul, hL, h_step_hyp_3686, hL', Matrix.transpose_mul, Matrix.transpose_mul,
      matrix_linear_eq_lem_6984, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hFc : ((2 : ℂ) • (H + Hᵀ)).map (starRingEnd ℂ) = (2 : ℂ) • (H + Hᵀ) := by
    have h_step_hyp_54330 : Hᵀ.map (starRingEnd ℂ) = H := by
      rw [Matrix.transpose_map, h_ne_zero_hyp_124, Matrix.transpose_transpose]
    ext i j
    have a := congrFun (congrFun h_ne_zero_hyp_124 i) j
    have b := congrFun (congrFun h_step_hyp_54330 i) j
    simp only [Matrix.map_apply] at a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_ofNat, a, b]
    ring
  have hR : toC (matrixMatrixDef_250 τ₀ * (1 - matrixLinearDef_416 τ₀ s * matrixLinearDef_416 τ₀ s)) * matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) =
      ((2 : ℂ) • (H + Hᵀ)) * matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) := by
    have := congrArg (fun X => X.map (starRingEnd ℂ)) h_eq_hyp_2992
    simp only [Matrix.map_mul] at this
    rwa [core_arithmetic_eq_lem_7464, matrix_abs_lt_lem_40, hFc] at this
  have hE := matrix_linear_eq_lem_5106 h h_eq_hyp_2992 hR
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    apply matrix_inj_eq_lem_20
    rw [core_arithmetic_eq_lem_19822, hE, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro x hx
    set wittSubspaceDef_1026 : artinGaloisDef_1040 g → ℂ := fun i => (x i : ℂ) with hxc
    have h_eq_hyp_2502 : star wittSubspaceDef_1026 = wittSubspaceDef_1026 := by
      funext i
      simp [wittSubspaceDef_1026]
    have e1 : ((star x ⬝ᵥ (matrixMatrixDef_250 τ₀ * (1 - matrixLinearDef_416 τ₀ s * matrixLinearDef_416 τ₀ s)) *ᵥ x : ℝ) : ℂ) =
        wittSubspaceDef_1026 ⬝ᵥ (toC (matrixMatrixDef_250 τ₀ * (1 - matrixLinearDef_416 τ₀ s * matrixLinearDef_416 τ₀ s)) *ᵥ wittSubspaceDef_1026) := by
      simp [wittSubspaceDef_1026, toC, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have matrix_linear_eq_lem_9940 : wittSubspaceDef_1026 ⬝ᵥ (H *ᵥ wittSubspaceDef_1026) = star (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) *ᵥ wittSubspaceDef_1026) ⬝ᵥ (D *ᵥ (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) *ᵥ wittSubspaceDef_1026)) := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, h_eq_hyp_2502]
    have e2 : wittSubspaceDef_1026 ⬝ᵥ (((2 : ℂ) • (H + Hᵀ)) *ᵥ wittSubspaceDef_1026) =
        4 * (star (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) *ᵥ wittSubspaceDef_1026) ⬝ᵥ (D *ᵥ (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) *ᵥ wittSubspaceDef_1026))) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec wittSubspaceDef_1026 Hᵀ, Matrix.vecMul_transpose, dotProduct_comm (H *ᵥ wittSubspaceDef_1026), matrix_linear_eq_lem_9940,
        smul_eq_mul]
      ring
    have hu : matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) *ᵥ wittSubspaceDef_1026 ≠ 0 := by
      intro hu0
      have hconj : matrixDef_792 τ₀ *ᵥ wittSubspaceDef_1026 = 0 := by
        funext i
        have := RingHom.map_mulVec (starRingEnd ℂ) (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀)) wittSubspaceDef_1026 i
        have hL' := matrix_abs_eq_zero_lem_14 (IsPolynomialRingsExistsPred102 τ₀)
        rw [core_arithmetic_eq_lem_14122] at hL'
        rw [hu0, hL'] at this
        have hx' : ⇑(starRingEnd ℂ) ∘ wittSubspaceDef_1026 = wittSubspaceDef_1026 := h_eq_hyp_2502
        rw [hx'] at this
        simpa using this.symm
      have mvpoly_poly_submodule_exists_lem_6 := split h
      have h0 : ((2 * I) • (1 : AbelianHeightsNs14 g ℂ)) *ᵥ wittSubspaceDef_1026 = 0 := by
        rw [← mvpoly_poly_submodule_exists_lem_6, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu0, ← Matrix.mulVec_mulVec wittSubspaceDef_1026 _ (matrixDef_792 τ₀),
          hconj]
        simp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have h_step_hyp_54412 : wittSubspaceDef_1026 = 0 := (smul_eq_zero.mp h0).resolve_left (by simp)
      apply hx
      funext i
      have := congrFun h_step_hyp_54412 i
      simpa [wittSubspaceDef_1026] using this
    have hpos := hD.dotProduct_mulVec_pos hu
    have h4 : (0 : ℂ) < ((star x ⬝ᵥ (matrixMatrixDef_250 τ₀ * (1 - matrixLinearDef_416 τ₀ s * matrixLinearDef_416 τ₀ s)) *ᵥ x : ℝ) : ℂ) := by
      rw [e1, hE, e2]
      exact mul_pos (by norm_num) hpos
    exact_mod_cast h4

end MatrixLinearNs2372.MatrixLinearNs484
