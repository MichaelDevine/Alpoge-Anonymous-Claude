import Proofs.Matrix.MatrixDetTraceLe9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.R
open Matrix aux_sym_9078
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem matrix_lt_lem_4 (red : aux_sym_4729.aux_sym_10314.auxDef_12687) (aux_sym_1247 : AuxNs459) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_9554 fun (c : ℝ) => 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), aux_sym_7418 c ((matrixDef_73 P.1)ᵀ * Q * matrixDef_73 P.1) χ := by
  refine (red n).aux_lem_508 fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := AuxNs6879.sum_le_of_matrix_lem_34 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have aux_sym_5665 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ aux_sym_5808 n :=
    ⟨((show (t • Q).IsSymm from aux_sym_5665.1).map _).smul _, im.symm ▸ aux_sym_5665⟩
  obtain ⟨γ, ⟨aux_sym_4960, aux_sym_9633⟩, r1, r2, aux_sym_1252, -⟩ := H _ hτ
  have x := (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((aux_sym_9078.aux_sym_47 γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := aux_sym_9633.1
  generalize aux_sym_9078.aux_sym_47 γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show AuxNs6879.aux_sym_1372 (fromBlocks A B C D) = fromBlocks (matrixDef_73 A) (matrixDef_73 B) (matrixDef_73 C) (matrixDef_73 D) from fromBlocks_map _ _ _ _ _,
    aux_sym_822, aux_sym_822, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at aux_sym_1252
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_step_16412 := aux_sym_9633.det_pos.ne'.isUnit
  have s1 : matrixDef_73 B * (matrixDef_73 C)ᵀ + -(matrixDef_73 A * (matrixDef_73 D)ᵀ) = -1 := by
    have := congrArg AuxNs6879.aux_sym_1372 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : matrixDef_73 D * (matrixDef_73 C)ᵀ + -(matrixDef_73 C * (matrixDef_73 D)ᵀ) = 0 := by
    have := congrArg AuxNs6879.aux_sym_1372 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : matrixDef_73 D * (t • Q)⁻¹ * (matrixDef_73 D)ᵀ + matrixDef_73 C * (t • Q) * (matrixDef_73 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (matrixDef_73 D)ᵀ - x.2.2.2 * (matrixDef_73 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ matrixDef_73 C i j ^ 2 := by
      simpa [matrixDef_73] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => matrixDef_73 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (matrixDef_73 C i))
    have a3 : 0 ≤ (matrixDef_73 D * (t • Q)⁻¹ * (matrixDef_73 D)ᵀ) i i := (aux_sym_5665.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have aux_sym_6438 : (matrixDef_73 C * (t • Q) * (matrixDef_73 C)ᵀ) i i = t * (matrixDef_73 C i ⬝ᵥ Q *ᵥ matrixDef_73 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have aux_sym_6135 := congrFun (congrFun S i) i
    have aux_sym_1912 := aux_sym_1252 (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_step_16412, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at aux_sym_1912
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans aux_sym_1912
    rw [Matrix.add_apply, aux_sym_6438] at aux_sym_6135
    have aux_sym_10581 : t * l ≤ Y⁻¹ i i := by nlinarith
    have aux_sym_6807 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_10581 (mul_nonneg (sq_nonneg c) (this.le.trans aux_sym_10581))]
  have z : matrixDef_73 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have aux_sym_7635 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have aux_sym_4725 : matrixDef_73 D * (matrixDef_73 A)ᵀ = 1 := (eq_of_matrix_lem_87 D Aᵀ).symm.trans (aux_sym_7635 ▸ map_one AuxNs6879.aux_sym_1372)
  have y : matrixDef_73 A * Q * (matrixDef_73 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (matrixDef_73 A) h_step_16412]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ aux_sym_5665.det_pos.ne'.isUnit, mul_assoc, aux_sym_4725, mul_one]
  have aux_sym_1530 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 aux_sym_7635, aux_sym_7635⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos aux_sym_1530 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos aux_sym_1530, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) aux_sym_1530.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (aux_sym_1252 m) aux_sym_1530.le
end aux_sym_6671.R
