import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.aux_sym_5475

private theorem trace_eq_zero_of_matrix_lem_4 {n : Type} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → Y = 0) := by
  obtain ⟨m, v, aux_sym_6589⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.posSemidef
  have h_step_12338 : ∀ i, (vecMulVec (v i) (star (v i)) * Y).trace = star (v i) ⬝ᵥ Y *ᵥ v i := by
    intro i
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]
  have aux_sym_6778 : (X * Y).trace = ∑ i, star (v i) ⬝ᵥ Y *ᵥ v i := by
    rw [aux_sym_6589, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => h_step_12338 i
  have hnn : ∀ i, 0 ≤ star (v i) ⬝ᵥ Y *ᵥ v i := fun i => hY.dotProduct_mulVec_nonneg _
  refine ⟨aux_sym_6778 ▸ Finset.sum_nonneg fun i _ => hnn i, fun h0 => ?_⟩
  rw [aux_sym_6778, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i] at h0
  have h_step_4577 : ∀ i, Y *ᵥ v i = 0 := fun i =>
    hY.dotProduct_mulVec_zero_iff.mp (h0 i (Finset.mem_univ _))
  have hYX : Y * X = 0 := by
    rw [aux_sym_6589, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    ext a b
    have := congrFun (h_step_4577 i) a
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul,
      this, zero_mul]
  have h_step_45997 : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
  calc Y = Y * X * X⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv X h_step_45997, Matrix.mul_one]
    _ = 0 := by rw [hYX, Matrix.zero_mul]

private theorem eq_zero_of_matrix_lem_42 {p r : Type} [Fintype p] [Fintype r]
    {H : Matrix p p ℝ} (hH : H.PosDef) {D : Matrix p r ℝ} (hD : Dᵀ * H * D = 0) : D = 0 := by
  have aux_sym_6589 : ∀ x : r → ℝ, D *ᵥ x = 0 := by
    intro x
    by_contra hx
    have hpos := hH.dotProduct_mulVec_pos hx
    have aux_sym_6647 : star (D *ᵥ x) ⬝ᵥ H *ᵥ (D *ᵥ x) = x ⬝ᵥ (Dᵀ * H * D) *ᵥ x := by
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
    rw [aux_sym_6647, hD, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  classical
  have := congrFun (aux_sym_6589 (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

theorem aux_lem_16220 : matrixTraceDef_5 := by
  intro p r _ _ _ _ H A B hH h_step_15694 hB
  have h_step_42719 : Hᵀ = H := by
    have h := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have h_step_31185 : Aᵀ * H = H * A := by
    have h : (H * A)ᵀ = H * A := h_step_15694
    rwa [transpose_mul, h_step_42719] at h
  obtain ⟨G, h_step_15761⟩ : ∃ G, G = Bᵀ * H * B := ⟨_, rfl⟩
  have hG : G.PosDef := by
    have h := hH.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial, ← h_step_15761] at h
  have h_step_38913 : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  have h_step_6257 : Gᵀ = G := by rw [h_step_15761, transpose_mul, transpose_mul, h_step_42719, transpose_transpose, Matrix.mul_assoc]
  have h_step_31791 : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, h_step_6257]
  obtain ⟨P, h_step_45036⟩ : ∃ P, P = aux_sym_3763 H B := ⟨_, rfl⟩
  have hP : P = B * G⁻¹ * Bᵀ * H := by rw [h_step_45036, h_step_15761]; rfl
  rw [← h_step_45036]
  have h_step_40482 : P * P = P := by
    calc P * P = B * (G⁻¹ * (Bᵀ * H * B)) * G⁻¹ * Bᵀ * H := by
          rw [hP]; simp only [Matrix.mul_assoc]
      _ = P := by rw [← h_step_15761, nonsing_inv_mul G h_step_38913, Matrix.mul_one, hP]
  have h_step_51282 : Pᵀ * H = H * P := by
    rw [hP]
    simp only [transpose_mul, transpose_transpose, h_step_42719, h_step_31791, Matrix.mul_assoc]
  obtain ⟨Q, h_step_49587⟩ : ∃ Q, Q = 1 - P := ⟨_, rfl⟩
  rw [← h_step_49587]
  have h_step_5724 : Qᵀ * H = H * Q := by
    rw [h_step_49587, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, h_step_51282,
      Matrix.one_mul, Matrix.mul_one]
  have h_step_2166 : Q * Q = Q := by
    calc Q * Q = 1 - P - P + P * P := by rw [h_step_49587]; noncomm_ring
      _ = Q := by rw [h_step_40482, h_step_49587]; abel
  obtain ⟨D, h_step_7547⟩ : ∃ D, D = Q * A * B := ⟨_, rfl⟩
  have hY : Dᵀ * H * D = Bᵀ * H * A * Q * A * B := by
    calc Dᵀ * H * D = Bᵀ * Aᵀ * (Qᵀ * H) * Q * A * B := by
          rw [h_step_7547]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (Aᵀ * H) * (Q * Q) * A * B := by rw [h_step_5724]; simp only [Matrix.mul_assoc]
      _ = Bᵀ * H * A * Q * A * B := by rw [h_step_31185, h_step_2166]; simp only [Matrix.mul_assoc]
  have aux_sym_6778 : (P * A * Q * A).trace = (G⁻¹ * (Dᵀ * H * D)).trace := by
    rw [hY, hP, show B * G⁻¹ * Bᵀ * H * A * Q * A = B * (G⁻¹ * Bᵀ * H * A * Q * A) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h_step_55100 : (Dᵀ * H * D).PosSemidef := by
    have h := hH.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨hnn, aux_sym_6647⟩ := trace_eq_zero_of_matrix_lem_4 hG.inv h_step_55100
  refine ⟨aux_sym_6778 ▸ hnn, fun h0 => ⟨G⁻¹ * Bᵀ * H * A * B, ?_⟩⟩
  have hD0 : D = 0 := eq_zero_of_matrix_lem_42 hH (aux_sym_6647 (aux_sym_6778 ▸ h0))
  have hAB : A * B = P * A * B := by
    have h : (1 - P) * A * B = 0 := by rw [← h_step_49587, ← h_step_7547, hD0]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  rw [hAB, hP]
  simp only [Matrix.mul_assoc]

end aux_sym_9078.aux_sym_5475
