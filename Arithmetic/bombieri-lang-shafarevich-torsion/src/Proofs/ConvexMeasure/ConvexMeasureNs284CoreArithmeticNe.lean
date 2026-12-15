import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2760MatrixSumMatrix

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs284

open Arithmetic2.Hyperbolic

variable {N R n : ℕ}

private theorem core_arithmetic_ne_zero_lem_284 (v : Space2 N) : star v ⬝ᵥ v = (matrixNormSumDef v : ℂ) := by
  simp only [dotProduct, matrixNormSumDef, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem convex_measure_eq_of_matrix_lem_106 (s : Fin R → Space2 N) (c : Matrix (Fin R) (Fin R) ℂ) (η : Space2 N) :
    star η ⬝ᵥ matrixSumMatrixDef_8 s c *ᵥ η = star (fun i => star η ⬝ᵥ s i) ⬝ᵥ c *ᵥ fun i => star η ⬝ᵥ s i := by
  simp only [matrixSumMatrixDef_8, sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h : (∑ x, η x * star (s i x)) = ∑ x, star (s i x) * η x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem matrix_linear_eq_lem_2988 (w : Space2 n) : matrixNormSumDef w = (star w ⬝ᵥ w).re := by
  rw [core_arithmetic_ne_zero_lem_284, Complex.ofReal_re]

private theorem matrix_eq_lem_742 (w : Space2 n) : convexMeasureDef_116 (1 : Matrix (Fin n) (Fin n) ℂ) w = matrixNormSumDef w := by
  rw [convexMeasureDef_116, one_mulVec, matrix_linear_eq_lem_2988]

private theorem convex_measure_prop_of_matrix_lem_10 (s : Fin R → Space2 N) {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) :
    (matrixSumMatrixDef_8 s c).IsHermitian := by
  unfold matrixSumMatrixDef_8 IsHermitian
  rw [conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hc.apply i k]

private theorem matrix_eq_lem_2800 (y : Space2 N) : (matrixDef_116 y).IsHermitian := by
  unfold matrixDef_116 IsHermitian
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private theorem matrix_linear_eq_of_matrix_lem_918 {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian) (u v : Space2 N) :
    star v ⬝ᵥ E *ᵥ u = star (star u ⬝ᵥ E *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, hE.eq, dotProduct_mulVec]

private theorem convex_measure_eq_zero_of_matrix_lem {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian)
    (h : ∀ v : Space2 N, (star v ⬝ᵥ E *ᵥ v).re = 0) : E = 0 := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ u v : Space2 N, (star u ⬝ᵥ E *ᵥ v).re = 0 := by
    intro u v
    have h1 := h (u + v)
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re, h u, h v] at h1
    rw [matrix_linear_eq_of_matrix_lem_918 hE u v, Complex.star_def, Complex.conj_re] at h1
    linarith
  have core_arithmetic_eq_lem_7230 : ∀ u v : Space2 N, star u ⬝ᵥ E *ᵥ v = 0 := by
    intro u v
    have h2 := core_arithmetic_eq_of_has_deriv_lem_2 u (Complex.I • v)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    refine Complex.ext (core_arithmetic_eq_of_has_deriv_lem_2 u v) ?_
    simpa using h2
  ext i j
  have h3 := core_arithmetic_eq_lem_7230 (Pi.single i 1) (Pi.single j 1)
  simpa using h3

private theorem convex_measure_eq_zero_lem_878 {y : Space2 N} (hy : matrixNormSumDef y = 1) (v : Space2 N) :
    star y ⬝ᵥ matrixDef_116 y *ᵥ v = 0 := by
  rw [matrixDef_116, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    core_arithmetic_ne_zero_lem_284, hy]
  simp

private theorem convex_measure_eq_of_matrix_lem_38 (y : Space2 N) (D : Matrix (Fin N) (Fin N) ℂ) (v : Space2 N) :
    star v ⬝ᵥ (matrixDef_116 y * D * matrixDef_116 y) *ᵥ v = star (matrixDef_116 y *ᵥ v) ⬝ᵥ D *ᵥ (matrixDef_116 y *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (matrix_eq_lem_2800 y).eq]

private theorem convex_measure_eq_zero_of_matrix_lem_4 {c : Matrix (Fin R) (Fin R) ℂ} {y : Space2 N} {s : Fin R → Space2 N}
    {b : Fin n → Space2 N} (hy : matrixNormSumDef y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space2 N, ξ ⬝ᵥ y = 0 → matrixNormSumDef (fun j => ξ ⬝ᵥ b j) = convexMeasureDef_116 c fun i => ξ ⬝ᵥ s i) :
    matrixDef_116 y * (matrixSumMatrixDef_8 b 1 - matrixSumMatrixDef_8 s c) * matrixDef_116 y = 0 := by
  refine convex_measure_eq_zero_of_matrix_lem ?_ fun v => ?_
  · have hD : (matrixSumMatrixDef_8 b 1 - matrixSumMatrixDef_8 s c).IsHermitian :=
      (convex_measure_prop_of_matrix_lem_10 b isHermitian_one).sub (convex_measure_prop_of_matrix_lem_10 s hc)
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, (matrix_eq_lem_2800 y).eq, hD.eq, Matrix.mul_assoc]
  · rw [convex_measure_eq_of_matrix_lem_38]
    set η := matrixDef_116 y *ᵥ v
    have hη : star η ⬝ᵥ y = 0 := by
      rw [star_dotProduct, convex_measure_eq_zero_lem_878 hy, star_zero]
    have h := hb (star η) hη
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, convex_measure_eq_of_matrix_lem_106, convex_measure_eq_of_matrix_lem_106]
    rw [matrix_linear_eq_lem_2988] at h
    simp only [convexMeasureDef_116, one_mulVec] at h ⊢
    linarith

private theorem sum_eq_lem_1110 (b : Fin n → Space2 N) :
    matrixSumMatrixDef_8 b 1 = ∑ j, vecMulVec (b j) (star (b j)) := by
  simp [matrixSumMatrixDef_8, one_apply, ite_smul]

private theorem convex_measure_eq_of_matrix_lem_56 {H : Matrix (Fin N) (Fin N) ℂ} {y : Space2 N} (h_matrix_mem_hyp_2 : H *ᵥ y = 0) :
    H * matrixDef_116 y = H := by
  rw [matrixDef_116, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, h_matrix_mem_hyp_2]
  simp

private theorem convex_measure_eq_of_matrix_lem_62 {H : Matrix (Fin N) (Fin N) ℂ} {y : Space2 N} (hH : H.IsHermitian)
    (h_matrix_mem_hyp_2 : H *ᵥ y = 0) : matrixDef_116 y * H = H := by
  have h : star y ᵥ* H = 0 := by
    rw [← hH.eq, ← star_mulVec, h_matrix_mem_hyp_2, star_zero]
  rw [matrixDef_116, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, h]
  simp

private theorem matrix_sum_eq_zero_lem_16 (y v : Space2 N) : matrixDef_116 y *ᵥ v = v - (star y ⬝ᵥ v) • y := by
  rw [matrixDef_116, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp

theorem sum_eq_of_matrix_lem_152 {N R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {c : Matrix (Fin R) (Fin R) ℂ}
    {y : Space2 N} {s : Fin R → Space2 N} {b : Fin n → Space2 N} (hy : matrixNormSumDef y = 1) (hH : H.IsHermitian)
    (h_matrix_mem_hyp_2 : H *ᵥ y = 0) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space2 N, ξ ⬝ᵥ y = 0 → matrixNormSumDef (fun j => ξ ⬝ᵥ b j) = convexMeasureDef_116 c fun i => ξ ⬝ᵥ s i) :
    ∑ j, convexMeasureDef_116 H (b j) = (H * matrixSumMatrixDef_8 s c).trace.re := by
  have hsum : ∑ j, convexMeasureDef_116 H (b j) = (H * matrixSumMatrixDef_8 b 1).trace.re := by
    rw [sum_eq_lem_1110, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [convexMeasureDef_116, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have witt_subspace_eq_zero_lem_174 := convex_measure_eq_zero_of_matrix_lem_4 hy hc hb
  have matrix_linear_mem_lem_1702 : (H * (matrixSumMatrixDef_8 b 1 - matrixSumMatrixDef_8 s c)).trace = 0 := by
    calc (H * (matrixSumMatrixDef_8 b 1 - matrixSumMatrixDef_8 s c)).trace
        = (matrixDef_116 y * (H * matrixDef_116 y * (matrixSumMatrixDef_8 b 1 - matrixSumMatrixDef_8 s c))).trace := by
          rw [convex_measure_eq_of_matrix_lem_56 h_matrix_mem_hyp_2, ← Matrix.mul_assoc, convex_measure_eq_of_matrix_lem_62 hH h_matrix_mem_hyp_2]
      _ = (H * (matrixDef_116 y * (matrixSumMatrixDef_8 b 1 - matrixSumMatrixDef_8 s c) * matrixDef_116 y)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [witt_subspace_eq_zero_lem_174, Matrix.mul_zero, trace_zero]
  rw [hsum]
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at matrix_linear_mem_lem_1702
  rw [matrix_linear_mem_lem_1702]

private theorem convex_measure_eq_lem_7124 (hG : CoreArithmeticStruct482) {y : Space2 N} (hy : matrixNormSumDef y = 1) (b : Fin n → Space2 N) :
    matrixMatrixDef_4 (Fin.cons y b : Fin (n + 1) → Space2 N) = matrixMatrixDef_4 (N := N) fun j => matrixDef_116 y *ᵥ b j := by
  have h_step_hyp_19990 : star y ⬝ᵥ y = 1 := by rw [core_arithmetic_ne_zero_lem_284, hy, Complex.ofReal_one]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a k =>
    if a = k then 1 else if k = 0 then -((Fin.cons 0 fun j => star y ⬝ᵥ b j : Fin (n + 1) → ℂ) a) else 0
  have artin_galois_le_lem_3434 : (fun a => ∑ k, M a k • (Fin.cons y b : Fin (n + 1) → Space2 N) k) =
      Fin.cons y fun j => matrixDef_116 y *ᵥ b j := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [M]
    · simp [M, Fin.sum_univ_succ, Fin.succ_ne_zero, matrix_sum_eq_zero_lem_16, Fin.succ_inj, sub_eq_neg_add]
  have diff_det_eq_of_matrix_lem_6 : M.det = 1 := by
    have hsub : M.submatrix Fin.succ Fin.succ = 1 := by
      ext a k
      simp [M, one_apply, Fin.succ_inj, Fin.succ_ne_zero]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, det_one]
    simp [M, (Fin.succ_ne_zero _).symm]
  have nat_deg_eq_of_mvpoly_poly_lem_12 := ((hG N (n + 1)).1 (Fin.cons y b)).2.2 M
  rw [artin_galois_le_lem_3434, diff_det_eq_of_matrix_lem_6, norm_one, one_pow, one_mul] at nat_deg_eq_of_mvpoly_poly_lem_12
  rw [← nat_deg_eq_of_mvpoly_poly_lem_12, matrixMatrixDef_4, matrixMatrixDef_4, det_succ_row_zero, Fin.sum_univ_succ]
  have h_step_hyp_36826 : ∀ j, star y ⬝ᵥ matrixDef_116 y *ᵥ b j = 0 := fun j => convex_measure_eq_zero_lem_878 hy _
  simp [h_step_hyp_19990, h_step_hyp_36826]
  rfl

private theorem convex_measure_eq_lem_1694 (hG : CoreArithmeticStruct482) (B : Fin n → Space2 N) :
    detSumMatrixDef n (matrixSumMatrixDef_8 B 1) = matrixMatrixDef_4 B := by
  set A : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l j => B j l
  have hA : matrixSumMatrixDef_8 B 1 = A * Aᴴ := by
    rw [sum_eq_lem_1110]
    ext l m
    simp [A, mul_apply, vecMulVec_apply, Matrix.sum_apply]
  have h_step_hyp_22058 : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖mvpolyPolyMvpolyDef B α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext a k
      simp [mul_apply]
    have hm : mvpolyPolyMvpolyDef B α = (A.submatrix α id).det := by
      rw [mvpolyPolyMvpolyDef, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, hm, Complex.star_def, Complex.mul_conj']
    norm_cast
  have h_le_hyp_9768 := ((hG N n).1 B).1
  rw [detSumMatrixDef, hA]
  simp only [h_step_hyp_22058]
  have h_step_hyp_41780 : (∑ α, ‖mvpolyPolyMvpolyDef B α‖ ^ 2) = matrixNormSumDef (mvpolyPolyMvpolyDef B) := rfl
  rw [h_step_hyp_41780, ← h_le_hyp_9768]
  have hpos : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem convex_measure_eq_of_matrix_lem_26 {N R n : ℕ} (hG : CoreArithmeticStruct482) {c : Matrix (Fin R) (Fin R) ℂ}
    {y : Space2 N} {s : Fin R → Space2 N} {b : Fin n → Space2 N} (hy : matrixNormSumDef y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space2 N, ξ ⬝ᵥ y = 0 → matrixNormSumDef (fun j => ξ ⬝ᵥ b j) = convexMeasureDef_116 c fun i => ξ ⬝ᵥ s i) :
    matrixMatrixDef_4 (Fin.cons y b : Fin (n + 1) → Space2 N) = detSumMatrixDef n (matrixDef_116 y * matrixSumMatrixDef_8 s c * matrixDef_116 y) := by
  have witt_subspace_eq_zero_lem_174 := convex_measure_eq_zero_of_matrix_lem_4 hy hc hb
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at witt_subspace_eq_zero_lem_174
  have hP : matrixDef_116 y * matrixSumMatrixDef_8 b 1 * matrixDef_116 y = matrixSumMatrixDef_8 (fun j => matrixDef_116 y *ᵥ b j) 1 := by
    rw [sum_eq_lem_1110, sum_eq_lem_1110, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have core_arithmetic_eq_lem_15176 : star (b j) ᵥ* matrixDef_116 y = star (matrixDef_116 y *ᵥ b j) := by
      rw [star_mulVec, (matrix_eq_lem_2800 y).eq]
    rw [mul_vecMulVec, vecMulVec_mul, core_arithmetic_eq_lem_15176]
  rw [← witt_subspace_eq_zero_lem_174, hP, convex_measure_eq_lem_1694 hG, convex_measure_eq_lem_7124 hG hy]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs284
