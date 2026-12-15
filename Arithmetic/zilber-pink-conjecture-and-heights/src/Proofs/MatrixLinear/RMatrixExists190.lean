import Proofs.MatrixLinear.RCardLeMatrix
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.R
open Matrix MatrixLinearNs2372
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem matrix_exists_lem_190 (red : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : ArtinGaloisNs94) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 3) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3500 fun (c : ℝ) => 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), ConvexMeasureNs1494 c ((matrixMatrixDef_80 P.1)ᵀ * Q * matrixMatrixDef_80 P.1) χ := by
  refine (red n).core_arithmetic_eq_lem_240 fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := CoreArithmeticNs4000.sum_le_of_matrix_lem_58 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have mvpolyPolyIdealDef_116 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ absDef_314 n :=
    ⟨((show (t • Q).IsSymm from mvpolyPolyIdealDef_116.1).map _).smul _, im.symm ▸ mvpolyPolyIdealDef_116⟩
  obtain ⟨γ, ⟨IsMatrixSumEqPred2, polynomial_rings_eq_lem_6492⟩, r1, r2, matrix_linear_le_lem_238, -⟩ := H _ hτ
  have x := (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((MatrixLinearNs2372.arithmeticAction γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := polynomial_rings_eq_lem_6492.1
  generalize MatrixLinearNs2372.arithmeticAction γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show CoreArithmeticNs4000.artin_galois_iff_lem_86 (fromBlocks A B C D) = fromBlocks (matrixMatrixDef_80 A) (matrixMatrixDef_80 B) (matrixMatrixDef_80 C) (matrixMatrixDef_80 D) from fromBlocks_map _ _ _ _ _,
    artinGaloisDef_132, artinGaloisDef_132, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at matrix_linear_le_lem_238
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_step_hyp_18576 := polynomial_rings_eq_lem_6492.det_pos.ne'.isUnit
  have s1 : matrixMatrixDef_80 B * (matrixMatrixDef_80 C)ᵀ + -(matrixMatrixDef_80 A * (matrixMatrixDef_80 D)ᵀ) = -1 := by
    have := congrArg CoreArithmeticNs4000.artin_galois_iff_lem_86 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : matrixMatrixDef_80 D * (matrixMatrixDef_80 C)ᵀ + -(matrixMatrixDef_80 C * (matrixMatrixDef_80 D)ᵀ) = 0 := by
    have := congrArg CoreArithmeticNs4000.artin_galois_iff_lem_86 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : matrixMatrixDef_80 D * (t • Q)⁻¹ * (matrixMatrixDef_80 D)ᵀ + matrixMatrixDef_80 C * (t • Q) * (matrixMatrixDef_80 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (matrixMatrixDef_80 D)ᵀ - x.2.2.2 * (matrixMatrixDef_80 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ matrixMatrixDef_80 C i j ^ 2 := by
      simpa [matrixMatrixDef_80] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => matrixMatrixDef_80 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (matrixMatrixDef_80 C i))
    have a3 : 0 ≤ (matrixMatrixDef_80 D * (t • Q)⁻¹ * (matrixMatrixDef_80 D)ᵀ) i i := (mvpolyPolyIdealDef_116.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have polynomial_rings_le_lem_1128 : (matrixMatrixDef_80 C * (t • Q) * (matrixMatrixDef_80 C)ᵀ) i i = t * (matrixMatrixDef_80 C i ⬝ᵥ Q *ᵥ matrixMatrixDef_80 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have polynomial_rings_le_lem_1056 := congrFun (congrFun S i) i
    have polynomial_rings_exists_lem_148 := matrix_linear_le_lem_238 (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_step_hyp_18576, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at polynomial_rings_exists_lem_148
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans polynomial_rings_exists_lem_148
    rw [Matrix.add_apply, polynomial_rings_le_lem_1128] at polynomial_rings_le_lem_1056
    have core_arithmetic_le_lem_6554 : t * l ≤ Y⁻¹ i i := by nlinarith
    have artin_galois_le_lem_2288 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_le_lem_6554 (mul_nonneg (sq_nonneg c) (this.le.trans core_arithmetic_le_lem_6554))]
  have z : matrixMatrixDef_80 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have core_arithmetic_le_lem_4728 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have core_arithmetic_le_lem_2850 : matrixMatrixDef_80 D * (matrixMatrixDef_80 A)ᵀ = 1 := (matrix_det_abs_exists_lem D Aᵀ).symm.trans (core_arithmetic_le_lem_4728 ▸ map_one CoreArithmeticNs4000.artin_galois_iff_lem_86)
  have y : matrixMatrixDef_80 A * Q * (matrixMatrixDef_80 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (matrixMatrixDef_80 A) h_step_hyp_18576]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ mvpolyPolyIdealDef_116.det_pos.ne'.isUnit, mul_assoc, core_arithmetic_le_lem_2850, mul_one]
  have convexMeasureDef_126 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 core_arithmetic_le_lem_4728, core_arithmetic_le_lem_4728⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos convexMeasureDef_126 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos convexMeasureDef_126, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) convexMeasureDef_126.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (matrix_linear_le_lem_238 m) convexMeasureDef_126.le
end PureShimura.R
