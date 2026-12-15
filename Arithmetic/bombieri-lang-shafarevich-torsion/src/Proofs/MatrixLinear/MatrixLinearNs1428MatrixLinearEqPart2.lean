import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

private theorem matrix_linear_eq_zero_of_matrix_lem_86 {n : Type} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → Y = 0) := by
  obtain ⟨m, v, core_arithmetic_eq_lem_15176⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.posSemidef
  have h_abs_hyp_36 : ∀ i, (vecMulVec (v i) (star (v i)) * Y).trace = star (v i) ⬝ᵥ Y *ᵥ v i := by
    intro i
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have matrix_linear_mem_lem_1702 : (X * Y).trace = ∑ i, star (v i) ⬝ᵥ Y *ᵥ v i := by
    rw [core_arithmetic_eq_lem_15176, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => h_abs_hyp_36 i
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ Y *ᵥ v i := fun i => hY.dotProduct_mulVec_nonneg _
  refine ⟨matrix_linear_mem_lem_1702 ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [matrix_linear_mem_lem_1702, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  have h_step_hyp_5208 : ∀ i, Y *ᵥ v i = 0 := fun i =>
    hY.dotProduct_mulVec_zero_iff.mp (h0 i (Finset.mem_univ _))
  have hYX : Y * X = 0 := by
    rw [core_arithmetic_eq_lem_15176, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext a b
    have := congrFun (h_step_hyp_5208 i) a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul,
      this, zero_mul]
  have h_det_hyp_82 : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  calc Y = Y * X * X⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv X h_det_hyp_82, Matrix.mul_one]
    _ = 0 := by rw [hYX, Matrix.zero_mul]

private theorem matrix_linear_eq_zero_of_matrix_lem_88 {p r : Type} [Fintype p] [Fintype r]
    {H : Matrix p p ℝ} (hH : H.PosDef) {D : Matrix p r ℝ} (hD : Dᵀ * H * D = 0) : D = 0 := by
  have core_arithmetic_eq_lem_15176 : ∀ x : r → ℝ, D *ᵥ x = 0 := by
    intro x
    by_contra hx
    have hpos := hH.dotProduct_mulVec_pos hx
    have witt_subspace_eq_zero_lem_174 : star (D *ᵥ x) ⬝ᵥ H *ᵥ (D *ᵥ x) = x ⬝ᵥ (Dᵀ * H * D) *ᵥ x := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
    rw [witt_subspace_eq_zero_lem_174, hD, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  classical
  have := congrFun (core_arithmetic_eq_lem_15176 (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem matrix_linear_eq_lem_6940 : MatrixInjStruct := by
  intro p r _ _ _ _ H A B hH h_log_height_hyp_28 hB
  have h_eq_hyp_7448 : Hᵀ = H := by
    have h := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have h_le_hyp_8720 : Aᵀ * H = H * A := by
    have h : (H * A)ᵀ = H * A := h_log_height_hyp_28
    rwa [transpose_mul, h_eq_hyp_7448] at h
  obtain ⟨G, h_step_hyp_17858⟩ : ∃ G, G = Bᵀ * H * B := ⟨_, rfl⟩
  have hG : G.PosDef := by
    have h := hH.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial, ← h_step_hyp_17858] at h
  have h_det_hyp_70 : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have h_le_hyp_1668 : Gᵀ = G := by rw [h_step_hyp_17858, transpose_mul, transpose_mul, h_eq_hyp_7448, transpose_transpose, Matrix.mul_assoc]
  have h_eq_hyp_5530 : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, h_le_hyp_1668]
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P, P = matrix_linear_iff_of_submodule_lem_24 H B := ⟨_, rfl⟩
  have hP : P = B * G⁻¹ * Bᵀ * H := by rw [h_step_hyp_50862, h_step_hyp_17858]; rfl
  rw [← h_step_hyp_50862]
  have h_eq_hyp_7050 : P * P = P := by
    calc P * P = B * (G⁻¹ * (Bᵀ * H * B)) * G⁻¹ * Bᵀ * H := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← h_step_hyp_17858, nonsing_inv_mul G h_det_hyp_70, Matrix.mul_one, hP]
  have h_step_hyp_57968 : Pᵀ * H = H * P := by
    rw [hP]
    simp only [transpose_mul, transpose_transpose, h_eq_hyp_7448, h_eq_hyp_5530, Matrix.mul_assoc]
  obtain ⟨Q, h_step_hyp_55996⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
  rw [← h_step_hyp_55996]
  have h_step_hyp_6560 : Qᵀ * H = H * Q := by
    rw [h_step_hyp_55996, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, h_step_hyp_57968,
      Matrix.one_mul, Matrix.mul_one]
  have h_step_hyp_2524 : Q * Q = Q := by
    calc Q * Q = 1 - P - P + P * P := by rw [h_step_hyp_55996]; noncomm_ring
      _ = Q := by rw [h_eq_hyp_7050, h_step_hyp_55996]; abel
  obtain ⟨D, h_step_hyp_8568⟩ : ∃ D, D = Q * A * B := ⟨_, rfl⟩
  have hY : Dᵀ * H * D = Bᵀ * H * A * Q * A * B := by
    calc Dᵀ * H * D = Bᵀ * Aᵀ * (Qᵀ * H) * Q * A * B := by
          rw [h_step_hyp_8568]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Aᵀ * H) * (Q * Q) * A * B := by rw [h_step_hyp_6560]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * H * A * Q * A * B := by rw [h_le_hyp_8720, h_step_hyp_2524]; simp only [Matrix.mul_assoc]
  have matrix_linear_mem_lem_1702 : (P * A * Q * A).trace = (G⁻¹ * (Dᵀ * H * D)).trace := by
    rw [hY, hP, show B * G⁻¹ * Bᵀ * H * A * Q * A = B * (G⁻¹ * Bᵀ * H * A * Q * A) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h_eq_hyp_9644 : (Dᵀ * H * D).PosSemidef := by
    have h := hH.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hnn, witt_subspace_eq_zero_lem_174⟩ := matrix_linear_eq_zero_of_matrix_lem_86 hG.inv h_eq_hyp_9644
  refine ⟨matrix_linear_mem_lem_1702 ▸ hnn, fun h0 => ⟨G⁻¹ * Bᵀ * H * A * B, ?_⟩⟩
  have hD0 : D = 0 := matrix_linear_eq_zero_of_matrix_lem_88 hH (witt_subspace_eq_zero_lem_174 (matrix_linear_mem_lem_1702 ▸ h0))
  have hAB : A * B = P * A * B := by
    have h : (1 - P) * A * B = 0 := by rw [← h_step_hyp_55996, ← h_step_hyp_8568, hD0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  rw [hAB, hP]
  simp only [Matrix.mul_assoc]

end MatrixLinearNs2372.MatrixLinearNs1428
