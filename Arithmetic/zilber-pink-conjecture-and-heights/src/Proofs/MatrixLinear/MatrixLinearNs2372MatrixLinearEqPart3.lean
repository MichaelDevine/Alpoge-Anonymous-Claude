import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma matrix_linear_eq_lem_3766 (t u : ArtinGaloisNs1088 g) : matrixDef_792 t * matrixDef_106 u = u - t := by
  simp [matrixDef_792, matrixDef_106, fromCols_mul_fromRows, sub_eq_add_neg]

private lemma matrix_linear_eq_lem_10866 (u D : ArtinGaloisNs1088 g) (h₁ : D * D⁻¹ = 1) (h₂ : D⁻¹ * D = 1) :
    matrixDef_106 (u + D) * D⁻¹ * matrixDef_792 u - matrixDef_106 u * D⁻¹ * matrixDef_792 (u + D) = 1 := by
  have hl : ∀ X : ArtinGaloisNs1088 g, D * (D⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  simp only [matrixDef_106, matrixDef_792]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_fromCols D⁻¹, mul_fromCols D⁻¹, fromRows_mul_fromCols,
    fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, hl]
    abel

private lemma matrix_linear_eq_lem_1256 (u D W s : ArtinGaloisNs1088 g) (hD : D⁻¹ * D = 1) (hW : W * (D⁻¹ + s) = 1) :
    (1 + matrixDef_106 u * s * matrixDef_792 u) * matrixDef_106 (u + D) = matrixDef_106 (u + W) * (1 + s * D) := by
  have h_le_hyp_4372 : W + W * s * D = D := by
    calc W + W * s * D = W * (D⁻¹ + s) * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc W D⁻¹ D, hD, Matrix.mul_one]
      _ = D := by rw [hW, Matrix.one_mul]
  have h_eq_hyp_322 : (u + W) * (1 + s * D) = u + D + u * s * D := by
    have h : (u + W) * (1 + s * D) = u + u * s * D + (W + W * s * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, h_le_hyp_4372]; abel
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (matrixDef_106 u * s), matrix_linear_eq_lem_3766, add_sub_cancel_left]
  simp only [matrixDef_106, fromRows_mul, h_eq_hyp_322, Matrix.one_mul]
  ext (i | i) j <;> simp [add_assoc]

private lemma matrix_linear_eq_lem_6974 (u D W s : ArtinGaloisNs1088 g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    matrixDef_792 (u + D) * (1 - matrixDef_106 u * s * matrixDef_792 u) = (1 + D * s) * matrixDef_792 (u + W) := by
  have h_step_hyp_6494 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have h_eq_hyp_322 : (1 + D * s) * (-(u + W)) = -(u + D) + D * s * (-u) := by
    have h : (1 + D * s) * (-(u + W)) = -(u + D * s * u) - (W + D * s * W) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h, h_step_hyp_6494, Matrix.mul_neg]; abel
  have h1 : matrixDef_792 (u + D) * (matrixDef_106 u * s * matrixDef_792 u) = -(D * s * matrixDef_792 u) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_eq_lem_3766, sub_add_cancel_left, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_neg_eq_add]
  simp only [matrixDef_792, mul_fromCols, h_eq_hyp_322, Matrix.mul_one]
  ext i (j | j) <;> simp

private lemma matrix_linear_eq_lem_9730 (u D W s : ArtinGaloisNs1088 g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    (1 - matrixDef_106 u * s * matrixDef_792 u) * matrixDef_106 (u + W) = matrixDef_106 (u + D) * (1 - s * W) := by
  have h_step_hyp_6494 : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have h_eq_hyp_322 : (u + D) * (1 - s * W) = u + W - u * s * W := by
    have h : (u + D) * (1 - s * W) = u - u * s * W + (D - D * s * W) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, sub_eq_of_eq_add h_step_hyp_6494.symm]; abel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (matrixDef_106 u * s), matrix_linear_eq_lem_3766, add_sub_cancel_left]
  simp only [matrixDef_106, fromRows_mul, h_eq_hyp_322, Matrix.one_mul]
  ext (i | i) j <;> simp [sub_eq_add_neg]

private lemma matrix_eq_zero_lem_60 (τ₀ s : ArtinGaloisNs1088 g) : IsMvpolyPolyMvpolyLePred2 τ₀ s * IsMvpolyPolyMvpolyLePred2 τ₀ s = 0 := by
  simp only [IsMvpolyPolyMvpolyLePred2, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀)) (matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀)), matrix_linear_eq_lem_3766, sub_self]
  simp

private lemma matrix_linear_eq_lem_10876 (τ : ArtinGaloisNs1088 g) (hτ : (τ.map im).PosDef) (c : ℂ) (hc : c * c = -1) (z : ArtinGaloisNs1088 g)
    (hz : z = (τ.map re).map ofReal + c • (τ.map im).map ofReal) :
    toC (artinGaloisDef_132 τ) * matrixDef_106 z = c • matrixDef_106 z ∧ matrixDef_792 z * toC (artinGaloisDef_132 τ) = -c • matrixDef_792 z := by
  set F : Matrix (Fin g) (Fin g) ℝ →+* ArtinGaloisNs1088 g := (ofRealHom : ℝ →+* ℂ).mapMatrix
  have hF : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ofReal = F A := fun _ => rfl
  have diff_det_eq_of_matrix_lem_6 : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.isUnit
  have h₁ : F (τ.map im) * F (τ.map im)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, map_one]
  have h₂ : F (τ.map im)⁻¹ * F (τ.map im) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, map_one]
  have h₁' : ∀ M : ArtinGaloisNs1088 g, F (τ.map im) * (F (τ.map im)⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' : ∀ M : ArtinGaloisNs1088 g, F (τ.map im)⁻¹ * (F (τ.map im) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hcx : toC (artinGaloisDef_132 τ) = fromBlocks (F (τ.map re) * F (τ.map im)⁻¹)
      (-(F (τ.map im) + F (τ.map re) * F (τ.map im)⁻¹ * F (τ.map re))) (F (τ.map im)⁻¹)
      (-(F (τ.map im)⁻¹ * F (τ.map re))) := by
    rw [toC, artinGaloisDef_132, fromBlocks_map]
    simp only [hF, map_mul, map_add, map_neg]
  rw [hF, hF] at hz
  subst hz
  have hr : ∀ (A B : ArtinGaloisNs1088 g), c • fromRows A B = fromRows (c • A) (c • B) := fun A B => by
    ext (i | i) j <;> simp
  have hl : ∀ (A B : ArtinGaloisNs1088 g), -c • fromCols A B = fromCols (-c • A) (-c • B) := fun A B => by
    ext i (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcx, matrixDef_106, fromBlocks_mul_fromRows, hr]
    congr 1
    · simp only [mul_add, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_one, smul_add, smul_smul,
        hc, neg_one_smul, neg_add]
      abel
    · simp only [mul_add, Matrix.mul_smul, h₂, Matrix.mul_one]
      abel
  · rw [hcx, matrixDef_792, fromCols_mul_fromBlocks, hl]
    congr 1
    · simp only [Matrix.one_mul, Matrix.neg_mul, add_mul, Matrix.smul_mul, h₁, neg_add, neg_smul]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        h₁', neg_neg, smul_add, smul_neg, smul_smul, hc, neg_smul, one_smul, neg_add, neg_mul]
      abel

private lemma matrix_linear_lt_lem_388 (τ : ArtinGaloisNs1088 g) : τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma matrix_linear_lt_lem_414 (τ : ArtinGaloisNs1088 g) : IsPolynomialRingsExistsPred102 τ = (τ.map re).map ofReal + (-I) • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp [IsPolynomialRingsExistsPred102]

private lemma matrix_mem_lem_70 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : core_arithmetic_le_lem_90 τ * matrixDef_106 τ = matrixDef_106 τ := by
  rw [core_arithmetic_le_lem_90, Matrix.smul_mul, (matrix_linear_eq_lem_10876 τ hτ.2 I I_mul_I τ (matrix_linear_lt_lem_388 τ)).1, smul_smul]
  simp

private lemma matrix_mem_lem_106 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : core_arithmetic_le_lem_90 τ * matrixDef_106 (IsPolynomialRingsExistsPred102 τ) = -matrixDef_106 (IsPolynomialRingsExistsPred102 τ) := by
  rw [core_arithmetic_le_lem_90, Matrix.smul_mul, (matrix_linear_eq_lem_10876 τ hτ.2 (-I) (by simp) (IsPolynomialRingsExistsPred102 τ) (matrix_linear_lt_lem_414 τ)).1, smul_smul]
  simp

private lemma matrix_mem_lem_44 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * core_arithmetic_le_lem_90 τ = matrixDef_792 (IsPolynomialRingsExistsPred102 τ) := by
  rw [core_arithmetic_le_lem_90, Matrix.mul_smul, (matrix_linear_eq_lem_10876 τ hτ.2 (-I) (by simp) (IsPolynomialRingsExistsPred102 τ) (matrix_linear_lt_lem_414 τ)).2, smul_smul]
  simp

private lemma matrix_linear_eq_lem_5596 {τ₀ : ArtinGaloisNs1088 g} (h_step_hyp_15398 : τ₀ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) :
    IsMvpolyPolyMvpolyLePred2 τ₀ s * core_arithmetic_le_lem_90 τ₀ = IsMvpolyPolyMvpolyLePred2 τ₀ s ∧ core_arithmetic_le_lem_90 τ₀ * IsMvpolyPolyMvpolyLePred2 τ₀ s = -IsMvpolyPolyMvpolyLePred2 τ₀ s := by
  refine ⟨?_, ?_⟩
  · rw [IsMvpolyPolyMvpolyLePred2, Matrix.mul_assoc, matrix_mem_lem_44 h_step_hyp_15398]
  · simp only [IsMvpolyPolyMvpolyLePred2, ← Matrix.mul_assoc, matrix_mem_lem_106 h_step_hyp_15398, Matrix.neg_mul]

private lemma matrix_linear_eq_zero_of_det_lem_16 {τ₀ : ArtinGaloisNs1088 g} (h_step_hyp_15398 : τ₀ ∈ absDef_314 g) (hD : IsUnit (τ₀ - IsPolynomialRingsExistsPred102 τ₀).det)
    (s : ArtinGaloisNs1088 g) (hs : IsUnit ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s).det) (w : PlacedSiteTensor g ℂ) (hw : WittSubspacePointsNs4 w (matrixLinearDef_1386 τ₀ s)) :
    matrixDef_792 τ₀ * (1 - IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrix_linear_exists_lem_20 w (core_arithmetic_le_lem_90 τ₀ + (2 : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * (1 + IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 τ₀ = 0 := by
  have hD1 : (τ₀ - IsPolynomialRingsExistsPred102 τ₀) * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ = 1 := mul_nonsing_inv _ hD
  have val_fld_5152 : (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ * (τ₀ - IsPolynomialRingsExistsPred102 τ₀) = 1 := nonsing_inv_mul _ hD
  have val_fld_3716 : ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s) * ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)⁻¹ = 1 := mul_nonsing_inv _ hs
  have val_fld_2744 : ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)⁻¹ * ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s) = 1 := nonsing_inv_mul _ hs
  have h_step_hyp_60550 : IsPolynomialRingsExistsPred102 τ₀ + (τ₀ - IsPolynomialRingsExistsPred102 τ₀) = τ₀ := add_sub_cancel _ _
  have hξ : IsMvpolyPolyMvpolyLePred2 τ₀ s = matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * s * matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) := rfl
  have hτ : matrixLinearDef_1386 τ₀ s = IsPolynomialRingsExistsPred102 τ₀ + ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)⁻¹ := rfl
  have hR := matrix_linear_eq_lem_1256 (IsPolynomialRingsExistsPred102 τ₀) (τ₀ - IsPolynomialRingsExistsPred102 τ₀) _ s val_fld_5152 val_fld_2744
  have hL := matrix_linear_eq_lem_6974 (IsPolynomialRingsExistsPred102 τ₀) (τ₀ - IsPolynomialRingsExistsPred102 τ₀) _ s hD1 val_fld_3716
  have hR' := matrix_linear_eq_lem_9730 (IsPolynomialRingsExistsPred102 τ₀) (τ₀ - IsPolynomialRingsExistsPred102 τ₀) _ s hD1 val_fld_3716
  rw [h_step_hyp_60550, ← hξ, ← hτ] at hR hL hR'
  have IsConvexMeasureExistsPred82 : core_arithmetic_le_lem_90 τ₀ + (2 : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s = (1 + IsMvpolyPolyMvpolyLePred2 τ₀ s) * core_arithmetic_le_lem_90 τ₀ * (1 - IsMvpolyPolyMvpolyLePred2 τ₀ s) := by
    obtain ⟨h₁, h₂⟩ := matrix_linear_eq_lem_5596 h_step_hyp_15398 s
    rw [add_mul, Matrix.one_mul, h₁, mul_sub, Matrix.mul_one, add_mul, h₂, matrix_eq_zero_lem_60, add_zero, two_smul]
    abel
  have hk : matrixDef_792 (matrixLinearDef_1386 τ₀ s) * (core_arithmetic_le_lem_90 τ₀ + (2 : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 (matrixLinearDef_1386 τ₀ s) = 0 := by
    rw [IsConvexMeasureExistsPred82]
    simp only [Matrix.mul_assoc]
    rw [hR', ← Matrix.mul_assoc (core_arithmetic_le_lem_90 τ₀), matrix_mem_lem_70 h_step_hyp_15398, ← Matrix.mul_assoc (1 + IsMvpolyPolyMvpolyLePred2 τ₀ s), hR]
    simp only [← Matrix.mul_assoc, matrix_linear_eq_lem_3766, sub_self, Matrix.zero_mul]
  have hk' := (hw _).1 hk
  rw [Matrix.mul_assoc _ (1 + IsMvpolyPolyMvpolyLePred2 τ₀ s), hR, hL]
  calc _ = (1 + (τ₀ - IsPolynomialRingsExistsPred102 τ₀) * s) * (matrixDef_792 (matrixLinearDef_1386 τ₀ s) * matrix_linear_exists_lem_20 w (core_arithmetic_le_lem_90 τ₀ + (2 : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) *
        matrixDef_106 (matrixLinearDef_1386 τ₀ s)) * (1 + s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hk', Matrix.mul_zero, Matrix.zero_mul]

private lemma abelian_heights_eq_lem_1074 (v : PlacedSiteTensor g ℂ) (Y Z : AbelianHeightsNs14 g ℂ) : matrix_linear_exists_lem_20 v (Y + Z) = matrix_linear_exists_lem_20 v Y + matrix_linear_exists_lem_20 v Z := by
  ext i j
  simp [matrix_linear_exists_lem_20, mul_add, Finset.sum_add_distrib]

private lemma artin_galois_eq_lem_66 (v : PlacedSiteTensor g ℂ) (c : ℂ) (Y : AbelianHeightsNs14 g ℂ) : matrix_linear_exists_lem_20 v (c • Y) = c • matrix_linear_exists_lem_20 v Y := by
  ext i j
  simp [matrix_linear_exists_lem_20, Finset.mul_sum, mul_left_comm]

private lemma matrix_linear_eq_lem_3422 (v : PlacedSiteTensor g ℂ) (Y Z : AbelianHeightsNs14 g ℂ) : matrix_linear_exists_lem_20 v (Y - Z) = matrix_linear_exists_lem_20 v Y - matrix_linear_exists_lem_20 v Z := by
  ext i j
  simp [matrix_linear_exists_lem_20, mul_sub, Finset.sum_sub_distrib]

private lemma matrix_linear_eq_lem_10064 (v : PlacedSiteTensor g ℤ) (Y : AbelianHeightsNs14 g ℝ) :
    matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (toC Y) = toC (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) Y) := by
  ext i j
  simp [matrix_linear_exists_lem_20, toC]

private lemma matrix_eq_lem_460 (A B : AbelianHeightsNs14 g ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma matrix_linear_eq_lem_13344 (A B : AbelianHeightsNs14 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j
  simp [toC]

private lemma matrix_linear_eq_lem_1138 (r : ℝ) (A : AbelianHeightsNs14 g ℝ) : toC (r • A) = (r : ℂ) • toC A := by
  ext i j
  simp [toC]

private lemma matrix_eq_zero_lem_22 (Y : AbelianHeightsNs14 g ℂ) : Y = toC (Y.map re) + I • toC (Y.map im) := by
  ext i j
  simp [toC, Complex.ext_iff]

private lemma matrix_linear_eq_zero_of_matrix_lem_58 {μ Q : AbelianHeightsNs14 g ℂ} {a b : Matrix (artinGaloisDef_1040 g) (Fin g) ℂ} {a' b' : Matrix (Fin g) (artinGaloisDef_1040 g) ℂ}
    {E : ArtinGaloisNs1088 g} (hμ : μ * μ = 1) (hQ : μ * Q - Q * μ = -((2 : ℂ) • Q)) (hb : μ * b = -b) (hb' : b' * μ = b')
    (h1 : a * E * b' - b * E * a' = 1) (ha : a' * Q * a = 0) : Q = 0 := by
  have h_step_hyp_2052 : μ * Q = Q * μ - (2 : ℂ) • Q := by rw [← sub_eq_zero, ← sub_add, hQ]; simp
  have h_step_hyp_13568 : Q * μ = μ * Q + (2 : ℂ) • Q := by rw [h_step_hyp_2052]; abel
  have e1 : μ * (Q * b) = (-3 : ℂ) • (Q * b) := by
    rw [← Matrix.mul_assoc, h_step_hyp_2052, Matrix.sub_mul, Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_neg]
    module
  have hQb : Q * b = 0 := by
    have h_eq_hyp_32 : Q * b = (9 : ℂ) • (Q * b) := by
      calc Q * b = (μ * μ) * (Q * b) := by rw [hμ, Matrix.one_mul]
        _ = (9 : ℂ) • (Q * b) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_smul, e1, smul_smul]; norm_num
    have h_dvd_hyp_98 : (8 : ℂ) • (Q * b) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h_eq_hyp_32, one_smul, sub_self]
    exact (smul_eq_zero.1 h_dvd_hyp_98).resolve_left (by norm_num)
  have e2 : b' * Q * μ = (3 : ℂ) • (b' * Q) := by
    rw [Matrix.mul_assoc, h_step_hyp_13568, Matrix.mul_add, ← Matrix.mul_assoc, hb', Matrix.mul_smul]
    module
  have h_eq_hyp_9456 : b' * Q = 0 := by
    have h_eq_hyp_32 : b' * Q = (9 : ℂ) • (b' * Q) := by
      calc b' * Q = b' * Q * (μ * μ) := by rw [hμ, Matrix.mul_one]
        _ = (9 : ℂ) • (b' * Q) := by
          rw [← Matrix.mul_assoc, e2, Matrix.smul_mul, e2, smul_smul]; norm_num
    have h_dvd_hyp_98 : (8 : ℂ) • (b' * Q) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h_eq_hyp_32, one_smul, sub_self]
    exact (smul_eq_zero.1 h_dvd_hyp_98).resolve_left (by norm_num)
  have linear_recurrence_eq_lem_486 : ∀ X : AbelianHeightsNs14 g ℂ, b' * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, h_eq_hyp_9456, Matrix.zero_mul]
  have linear_recurrence_eq_lem_500 : ∀ X : Matrix (Fin g) (artinGaloisDef_1040 g) ℂ, Q * (b * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hQb, Matrix.zero_mul]
  have linear_recurrence_eq_lem_320 : ∀ X : Matrix (Fin g) (artinGaloisDef_1040 g) ℂ, a' * (Q * (a * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.zero_mul]
  calc Q = (a * E * b' - b * E * a') * Q * (a * E * b' - b * E * a') := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, Matrix.mul_zero,
        sub_self]

private lemma matrix_linear_eq_zero_of_det_lem_10 (h1 : coefficientNorm) (h3 : ArtinGaloisNs1838) (h5 : MatrixLinearNs992) (h7 : CoreArithmeticNs1968) {τ₀ : ArtinGaloisNs1088 g}
    (h_step_hyp_15398 : τ₀ ∈ absDef_314 g) (hD : IsUnit (τ₀ - IsPolynomialRingsExistsPred102 τ₀).det) {𝔥 : Lie g} {N : ℕ} {v : PlacedSiteTensor g ℤ}
    (hN : ArtinGaloisNs1668 𝔥 τ₀) (hA : ConvexMeasureNs1540 𝔥 τ₀) (hP : MatrixLinearNs80 𝔥 N v) :
    matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (core_arithmetic_le_lem_90 τ₀) = (N : ℂ) • core_arithmetic_le_lem_90 τ₀ ∧ ∀ s : ArtinGaloisNs1088 g, s.IsSymm →
      matrixDef_792 τ₀ * (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * matrixDef_106 τ₀ = 0 →
        s ∈ slice 𝔥 τ₀ := by
  obtain ⟨-, -, -, -, -, h_step_hyp_27034⟩ := h5 g 𝔥 τ₀ hN
  obtain ⟨heR, heN, -, h_step_hyp_25064⟩ := h_step_hyp_27034 N v hP
  have hK : ∀ A : AbelianHeightsNs14 g ℝ, matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (toC (artinGaloisDef_132 τ₀) * toC A - toC A * toC (artinGaloisDef_132 τ₀)) =
      toC (artinGaloisDef_132 τ₀) * matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (toC A) -
        matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (toC A) * toC (artinGaloisDef_132 τ₀) := by
    intro A
    rw [← matrix_eq_lem_460, ← matrix_eq_lem_460, ← matrix_linear_eq_lem_13344, matrix_linear_eq_lem_10064, h_step_hyp_25064, matrix_linear_eq_lem_10064, matrix_linear_eq_lem_13344, matrix_eq_lem_460, matrix_eq_lem_460]
  have h_step_hyp_57348 : ∀ Y : AbelianHeightsNs14 g ℂ, matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (core_arithmetic_le_lem_90 τ₀ * Y - Y * core_arithmetic_le_lem_90 τ₀) =
      core_arithmetic_le_lem_90 τ₀ * matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) Y - matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) Y * core_arithmetic_le_lem_90 τ₀ := by
    intro Y
    have hY := matrix_eq_zero_lem_22 Y
    have key : toC (artinGaloisDef_132 τ₀) * Y - Y * toC (artinGaloisDef_132 τ₀) =
        (toC (artinGaloisDef_132 τ₀) * toC (Y.map re) - toC (Y.map re) * toC (artinGaloisDef_132 τ₀)) +
          I • (toC (artinGaloisDef_132 τ₀) * toC (Y.map im) - toC (Y.map im) * toC (artinGaloisDef_132 τ₀)) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have h_step_hyp_18352 : matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (toC (artinGaloisDef_132 τ₀) * Y - Y * toC (artinGaloisDef_132 τ₀)) =
        toC (artinGaloisDef_132 τ₀) * matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) Y - matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) Y * toC (artinGaloisDef_132 τ₀) := by
      rw [key, abelian_heights_eq_lem_1074, artin_galois_eq_lem_66, hK, hK]
      conv_rhs => rw [hY, abelian_heights_eq_lem_1074, artin_galois_eq_lem_66]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [core_arithmetic_le_lem_90, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_sub, artin_galois_eq_lem_66, h_step_hyp_18352, smul_sub]
  have h_eq_hyp_9392 : matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (core_arithmetic_le_lem_90 τ₀) = (N : ℂ) • core_arithmetic_le_lem_90 τ₀ := by
    rw [core_arithmetic_le_lem_90, artin_galois_eq_lem_66, matrix_linear_eq_lem_10064, heN _ hA.2.2, matrix_linear_eq_lem_1138, smul_comm, Complex.ofReal_natCast]
  refine ⟨h_eq_hyp_9392, fun s hs h => ?_⟩
  have h_le_hyp_3934 : core_arithmetic_le_lem_90 τ₀ * core_arithmetic_le_lem_90 τ₀ = 1 := by
    have hm1 : toC (-1 : AbelianHeightsNs14 g ℝ) = -1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]
    rw [core_arithmetic_le_lem_90, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← matrix_eq_lem_460, ((h1 g).1 τ₀ h_step_hyp_15398).1, hm1]
    simp
  obtain ⟨hξμ, h_step_hyp_28774⟩ := matrix_linear_eq_lem_5596 h_step_hyp_15398 s
  have matrix_det_le_of_cont_lem : core_arithmetic_le_lem_90 τ₀ * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * core_arithmetic_le_lem_90 τ₀ = (-2 : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s := by
    rw [h_step_hyp_28774, hξμ]; module
  have h_step_hyp_4702 : core_arithmetic_le_lem_90 τ₀ * matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) * core_arithmetic_le_lem_90 τ₀ =
      (-2 : ℂ) • matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) := by
    rw [← h_step_hyp_57348, matrix_det_le_of_cont_lem, artin_galois_eq_lem_66]
  have hQ : core_arithmetic_le_lem_90 τ₀ * (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) -
      (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * core_arithmetic_le_lem_90 τ₀ =
        -((2 : ℂ) • (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s)) := by
    have e : core_arithmetic_le_lem_90 τ₀ * (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) -
        (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s) * core_arithmetic_le_lem_90 τ₀ =
        (core_arithmetic_le_lem_90 τ₀ * matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) - matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) * core_arithmetic_le_lem_90 τ₀) -
          (N : ℂ) • (core_arithmetic_le_lem_90 τ₀ * IsMvpolyPolyMvpolyLePred2 τ₀ s - IsMvpolyPolyMvpolyLePred2 τ₀ s * core_arithmetic_le_lem_90 τ₀) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e, h_step_hyp_4702, matrix_det_le_of_cont_lem]
    module
  have hsplit : matrixDef_106 τ₀ * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ * matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀) - matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ * matrixDef_792 τ₀ = 1 := by
    have := matrix_linear_eq_lem_10866 (IsPolynomialRingsExistsPred102 τ₀) (τ₀ - IsPolynomialRingsExistsPred102 τ₀) (Matrix.mul_nonsing_inv _ hD) (Matrix.nonsing_inv_mul _ hD)
    have hb : IsPolynomialRingsExistsPred102 τ₀ + (τ₀ - IsPolynomialRingsExistsPred102 τ₀) = τ₀ := by abel
    rwa [hb] at this
  have h_step_hyp_36898 : matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) = (N : ℂ) • IsMvpolyPolyMvpolyLePred2 τ₀ s :=
    sub_eq_zero.1 (matrix_linear_eq_zero_of_matrix_lem_58 h_le_hyp_3934 hQ (matrix_mem_lem_106 h_step_hyp_15398) (matrix_mem_lem_44 h_step_hyp_15398) hsplit h)
  have happ : matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℂ)) (IsMvpolyPolyMvpolyLePred2 τ₀ s) =
      toC (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) ((IsMvpolyPolyMvpolyLePred2 τ₀ s).map re)) +
        I • toC (matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) ((IsMvpolyPolyMvpolyLePred2 τ₀ s).map im)) := by
    conv_lhs => rw [matrix_eq_zero_lem_22 (IsMvpolyPolyMvpolyLePred2 τ₀ s)]
    rw [abelian_heights_eq_lem_1074, artin_galois_eq_lem_66, matrix_linear_eq_lem_10064, matrix_linear_eq_lem_10064]
  have h_step_hyp_1538 : ∀ i j, matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) ((IsMvpolyPolyMvpolyLePred2 τ₀ s).map re) i j = N * (IsMvpolyPolyMvpolyLePred2 τ₀ s).map re i j ∧
      matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) ((IsMvpolyPolyMvpolyLePred2 τ₀ s).map im) i j = N * (IsMvpolyPolyMvpolyLePred2 τ₀ s).map im i j := by
    intro i j
    have := congrFun (congrFun (happ.symm.trans h_step_hyp_36898) i) j
    simp only [toC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ext_iff] at this
    simpa using this
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
  have hmem : ∀ X : AbelianHeightsNs14 g ℝ, (∀ i j, matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) X i j = N * X i j) → X ∈ matrixLinearDef_666 𝔥 := by
    intro X hX
    have hX' : X = (N : ℝ)⁻¹ • matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) X := by
      ext i j
      rw [Matrix.smul_apply, hX, smul_eq_mul, inv_mul_cancel_left₀ hpos]
    rw [hX']
    exact Submodule.smul_mem _ _ (heR X)
  have hcs : IsMvpolyPolyMvpolyLePred2 τ₀ s ∈ core_arithmetic_le_lem 𝔥 := by
    rw [matrix_eq_zero_lem_22 (IsMvpolyPolyMvpolyLePred2 τ₀ s)]
    exact (((h3 g).2.2 𝔥).1 _ _).2 ⟨hmem _ fun i j => (h_step_hyp_1538 i j).1, hmem _ fun i j => (h_step_hyp_1538 i j).2⟩
  exact (((h7 g τ₀ h_step_hyp_15398).2.2.2 𝔥 hN).2.1 s).2 ⟨hs, hcs⟩


theorem PolynomialRingsNs642.matrix_linear_eq_lem_4576 : coefficientNorm → ArtinGaloisNs1838 → MatrixLinearNs992 → PolynomialRingsNs2206 → CoreArithmeticNs1968 → ArtinGaloisNs2432 → IsMatrixLinearEqZeroPred34 := by
  intro h1 h3 h5 core_arithmetic_eq_lem_23628 h7 h_step_hyp_13094 g τ₀ h_step_hyp_15398
  obtain ⟨matrix_linear_eq_lem_10524, h_step_hyp_2388, h_step_hyp_28598, -⟩ := core_arithmetic_eq_lem_23628 g τ₀ h_step_hyp_15398
  have hD : IsUnit (τ₀ - IsPolynomialRingsExistsPred102 τ₀).det := by
    have h0 : (0 : ArtinGaloisNs1088 g) ∈ matrix_linear_eq_lem_10600 τ₀ := by rw [← h_step_hyp_28598]; exact (matrix_linear_eq_lem_10524 τ₀ h_step_hyp_15398).1
    have h := (h_step_hyp_2388 0 h0).2.2
    rw [add_zero] at h
    exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 h)
  refine ⟨matrix_linear_eq_lem_5596 h_step_hyp_15398, fun s hs w hw =>
    matrix_linear_eq_zero_of_det_lem_16 h_step_hyp_15398 hD s (isUnit_iff_ne_zero.2 (h_step_hyp_2388 s hs).2.2) w hw, ?_⟩
  intro 𝔥 N v hA hP
  exact matrix_linear_eq_zero_of_det_lem_10 h1 h3 h5 h7 h_step_hyp_15398 hD ((h_step_hyp_13094 g τ₀).2.1 𝔥 hA).1 hA hP

end MatrixLinearNs2372
