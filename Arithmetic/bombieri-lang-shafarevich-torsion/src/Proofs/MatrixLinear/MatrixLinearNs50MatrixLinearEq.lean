import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart2
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs50
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

lemma matrix_linear_eq_zero_lem_1338 {g : ℕ} (J W : AbelianHeightsNs14 g ℝ) (matrix_eq_zero_lem_168 : J * J = -1)
    (hW : J * W = -(W * J)) : W.trace = 0 := by
  have h1 : (W * J * J).trace = -W.trace := by
    rw [Matrix.mul_assoc, matrix_eq_zero_lem_168, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h2 : (W * J * J).trace = W.trace := by
    rw [Matrix.trace_mul_comm (W * J) J, ← Matrix.mul_assoc, hW, Matrix.neg_mul,
      Matrix.mul_assoc, matrix_eq_zero_lem_168, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  linarith

lemma matrix_linear_lt_of_matrix_lem_2 {n : Type} [Fintype n] [DecidableEq n]
    (Z P : Matrix n n ℝ) (hP : P.PosDef) (IsConvexMeasureExistsPred82 : Z ≠ 0) : 0 < (Z * P * Zᵀ).trace := by
  have key : ∀ i, (Z * P * Zᵀ).diag i = Z i ⬝ᵥ (P *ᵥ Z i) := fun i => by
    simp [Matrix.diag, Matrix.mul_mul_apply]
  obtain ⟨i, hi⟩ : ∃ i, Z i ≠ 0 := by
    by_contra h
    push Not at h
    exact IsConvexMeasureExistsPred82 (funext h)
  unfold Matrix.trace
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [key]
    by_cases hj : Z j = 0
    · simp [hj]
    · simpa using (hP.dotProduct_mulVec_pos hj).le
  · rw [key]
    simpa using hP.dotProduct_mulVec_pos hi

open scoped MatrixOrder in
lemma matrix_linear_lt_lem_78 {g : ℕ} (Q Y P : AbelianHeightsNs14 g ℝ) (hQ : Q.PosDef) (hP : P.PosDef)
    (h_step_hyp_59902 : Q * Y = Yᵀ * Q) (hY : Y ≠ 0) : 0 < (Y * Y * (P * Q)).trace := by
  obtain ⟨C, hC⟩ : ∃ C : AbelianHeightsNs14 g ℝ, Q = Cᵀ * C := by
    refine ⟨CFC.sqrt Q, ?_⟩
    have h0 : 0 ≤ Q := hQ.posSemidef.nonneg
    have hs : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := by
      have := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
    rw [hs, CFC.sqrt_mul_sqrt_self Q h0]
  have h_step_hyp_33500 : C * Y ≠ 0 := by
    intro h
    apply hY
    have h_step_hyp_11164 : Q * Y = 0 := by rw [hC, Matrix.mul_assoc, h, Matrix.mul_zero]
    have hu := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
    calc Y = Q⁻¹ * Q * Y := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, h_step_hyp_11164, Matrix.mul_zero]
  have e : (Y * Y * (P * Q)).trace = (C * Y * P * (C * Y)ᵀ).trace := by
    rw [show Y * Y * (P * Q) = (Y * Y * P) * Q by noncomm_ring,
      Matrix.trace_mul_comm (Y * Y * P) Q,
      show Q * (Y * Y * P) = (Q * Y) * Y * P by noncomm_ring, h_step_hyp_59902, hC, Matrix.transpose_mul,
      show Yᵀ * (Cᵀ * C) * Y * P = (Yᵀ * Cᵀ) * (C * Y * P) by noncomm_ring,
      Matrix.trace_mul_comm (Yᵀ * Cᵀ) (C * Y * P)]
  rw [e]
  exact matrix_linear_lt_of_matrix_lem_2 (C * Y) P hP h_step_hyp_33500

lemma matrix_linear_eq_lem_1438 {g : ℕ} (J₀ J Y N : AbelianHeightsNs14 g ℝ) (hJ₀ : J₀ * J₀ = -1)
    (hanti : J₀ * Y + Y * J₀ = 0) (hrel : J * (1 + Y) = (1 + Y) * J₀)
    (hMN : (1 - Y * Y) * N = 1) (hNM : N * (1 - Y * Y) = 1) :
    -(J₀ * J).trace = (2 * g : ℝ) + 2 * (Y * Y * N).trace := by
  have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
  have h_step_hyp_5952 : J₀ * (Y * Y) = Y * Y * J₀ := by
    calc J₀ * (Y * Y) = J₀ * Y * Y := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * Y := by rw [hJY]
      _ = -(Y * (J₀ * Y)) := by noncomm_ring
      _ = -(Y * -(Y * J₀)) := by rw [hJY]
      _ = Y * Y * J₀ := by noncomm_ring
  have h_step_hyp_7114 : J₀ * (1 - Y * Y) = (1 - Y * Y) * J₀ := by
    calc J₀ * (1 - Y * Y) = J₀ - J₀ * (Y * Y) := by noncomm_ring
      _ = J₀ - Y * Y * J₀ := by rw [h_step_hyp_5952]
      _ = (1 - Y * Y) * J₀ := by noncomm_ring
  have h_le_hyp_5780 : J₀ * N = N * J₀ := by
    calc J₀ * N = (N * (1 - Y * Y)) * J₀ * N := by rw [hNM, Matrix.one_mul]
      _ = N * ((1 - Y * Y) * J₀) * N := by noncomm_ring
      _ = N * (J₀ * (1 - Y * Y)) * N := by rw [h_step_hyp_7114]
      _ = N * J₀ * ((1 - Y * Y) * N) := by noncomm_ring
      _ = N * J₀ := by rw [hMN, Matrix.mul_one]
  have matrix_eq_zero_lem_168 : J = (1 + Y) * J₀ * (1 - Y) * N := by
    calc J = J * ((1 - Y * Y) * N) := by rw [hMN, Matrix.mul_one]
      _ = J * (1 + Y) * (1 - Y) * N := by noncomm_ring
      _ = (1 + Y) * J₀ * (1 - Y) * N := by rw [hrel]
  have h_step_hyp_57096 : J₀ * (1 + Y) = (1 - Y) * J₀ := by
    calc J₀ * (1 + Y) = J₀ + (J₀ * Y + Y * J₀) - Y * J₀ := by noncomm_ring
      _ = (1 - Y) * J₀ := by rw [hanti]; noncomm_ring
  have key : J₀ * J = -((1 - Y * Y) * N + Y * Y * N + Y * Y * N - Y * N - Y * N) := by
    rw [matrix_eq_zero_lem_168]
    calc J₀ * ((1 + Y) * J₀ * (1 - Y) * N) = (J₀ * (1 + Y)) * J₀ * (1 - Y) * N := by noncomm_ring
      _ = (1 - Y) * (J₀ * J₀) * (1 - Y) * N := by rw [h_step_hyp_57096]; noncomm_ring
      _ = _ := by rw [hJ₀]; noncomm_ring
  have h_eq_zero_hyp_34 : (Y * N).trace = 0 := by
    refine matrix_linear_eq_zero_lem_1338 J₀ (Y * N) hJ₀ ?_
    calc J₀ * (Y * N) = (J₀ * Y) * N := by rw [Matrix.mul_assoc]
      _ = -(Y * J₀) * N := by rw [hJY]
      _ = -(Y * (J₀ * N)) := by noncomm_ring
      _ = -(Y * (N * J₀)) := by rw [h_le_hyp_5780]
      _ = -(Y * N * J₀) := by noncomm_ring
  rw [key, Matrix.trace_neg, neg_neg, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, hMN, Matrix.trace_one, h_eq_zero_hyp_34]
  simp only [Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

lemma matrix_linear_lt_lem_432 {g : ℕ} (τ₀ τ : ArtinGaloisNs1088 g) (h₀ : τ₀ ∈ absDef_314 g) (h : τ ∈ absDef_314 g)
    (coeff_ne_zero_of_val_lem : τ ≠ τ₀) : (2 * g : ℝ) < -(artinGaloisDef_132 τ₀ * artinGaloisDef_132 τ).trace := by
  obtain ⟨h_step_hyp_21606, h_step_hyp_37586, h_step_hyp_20266, -⟩ := matrix_linear_eq_lem_1422 g τ₀ h₀
  obtain ⟨h_step_hyp_49526, h_step_hyp_28738, h_step_hyp_35762, -⟩ := core_arithmetic_eq_lem_2146 g τ₀ h₀
  obtain ⟨h_step_hyp_60306, h_step_hyp_6220, h_step_hyp_43780, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ₀ h₀
  have artin_galois_eq_lem_3870 : co τ₀ τ ∈ matrix_linear_eq_lem_10600 τ₀ := (h_step_hyp_21606 τ h).1
  have hus : matrixLinearDef_1386 τ₀ (co τ₀ τ) = τ := (h_step_hyp_21606 τ h).2
  obtain ⟨h_step_hyp_3704, h_step_hyp_28098⟩ := h_step_hyp_49526 (co τ₀ τ) artin_galois_eq_lem_3870.1
  obtain ⟨hrel, hR⟩ := h_step_hyp_35762 (co τ₀ τ) artin_galois_eq_lem_3870
  rw [hus] at hrel
  unfold matrixMatrixDef_250 at hR h_step_hyp_43780
  have hanti : artinGaloisDef_132 τ₀ * matrixLinearDef_416 τ₀ (co τ₀ τ) + matrixLinearDef_416 τ₀ (co τ₀ τ) * artinGaloisDef_132 τ₀ = 0 := by
    simpa [norm_sum_le_lem, LinearMap.mem_ker] using h_step_hyp_28098
  have h_mem_hyp_2608 : matrixLinearDef_416 τ₀ (co τ₀ τ) ≠ 0 := by
    intro hY
    have hz : matrixLinearDef_416 τ₀ 0 = 0 := by ext i j; simp [matrixLinearDef_416, IsMvpolyPolyMvpolyLePred2]
    obtain ⟨s', -, huniq⟩ := h_step_hyp_28738 0 (Submodule.zero_mem _) (by simp [PolynomialRingsNs660])
    have hs0 : co τ₀ τ = 0 :=
      (huniq _ ⟨artin_galois_eq_lem_3870.1, hY⟩).trans (huniq 0 ⟨Matrix.isSymm_zero, hz⟩).symm
    apply coeff_ne_zero_of_val_lem
    calc τ = matrixLinearDef_1386 τ₀ (co τ₀ τ) := hus.symm
      _ = matrixLinearDef_1386 τ₀ (co τ₀ τ₀) := by rw [hs0, h_step_hyp_20266]
      _ = τ₀ := (h_step_hyp_21606 τ₀ h₀).2
  generalize matrixLinearDef_416 τ₀ (co τ₀ τ) = Y at h_step_hyp_3704 hanti hrel hR h_mem_hyp_2608
  generalize artinGaloisDef_132 τ₀ = J₀ at h_step_hyp_60306 h_step_hyp_6220 hanti hrel hR h_step_hyp_43780 ⊢
  generalize artinGaloisDef_132 τ = J at hrel ⊢
  generalize h_step_hyp_55996 : -(Matrix.J (Fin g) ℝ * J₀) = Q₀ at hR h_step_hyp_43780
  have h_step_hyp_59902 : Q₀ * Y = Yᵀ * Q₀ := by
    have hJY : J₀ * Y = -(Y * J₀) := eq_neg_of_add_eq_zero_left hanti
    have h_matrix_hyp_12 : Matrix.J (Fin g) ℝ * Y = -(Yᵀ * Matrix.J (Fin g) ℝ) :=
      eq_neg_of_add_eq_zero_right h_step_hyp_3704
    rw [← h_step_hyp_55996]
    calc -(Matrix.J (Fin g) ℝ * J₀) * Y = -(Matrix.J (Fin g) ℝ * (J₀ * Y)) := by noncomm_ring
      _ = -(Matrix.J (Fin g) ℝ * -(Y * J₀)) := by rw [hJY]
      _ = (Matrix.J (Fin g) ℝ * Y) * J₀ := by noncomm_ring
      _ = -(Yᵀ * Matrix.J (Fin g) ℝ) * J₀ := by rw [h_matrix_hyp_12]
      _ = Yᵀ * -(Matrix.J (Fin g) ℝ * J₀) := by noncomm_ring
  have h_step_hyp_32280 : IsUnit (Q₀ * (1 - Y * Y)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hR.isUnit
  have hNM : ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) * (1 - Y * Y) = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_step_hyp_32280]
  have hMN : (1 - Y * Y) * ((Q₀ * (1 - Y * Y))⁻¹ * Q₀) = 1 := mul_eq_one_comm.1 hNM
  have e := matrix_linear_eq_lem_1438 J₀ J Y _ h_step_hyp_60306 hanti hrel hMN hNM
  have hpos := matrix_linear_lt_lem_78 Q₀ Y _ h_step_hyp_43780 hR.inv h_step_hyp_59902 h_mem_hyp_2608
  linarith

end MatrixLinearNs2372.MatrixLinearNs50
