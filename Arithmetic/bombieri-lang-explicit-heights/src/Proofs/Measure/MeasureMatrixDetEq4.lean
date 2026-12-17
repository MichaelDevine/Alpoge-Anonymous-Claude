import Proofs.General.AuxLemmas407
import Proofs.Matrix.MatrixDetComplex4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs5

open aux_sym_5167.AuxNs5459

variable {N R n : ℕ}

private theorem complex_eq_lem_290 (v : AuxStruct22 N) : star v ⬝ᵥ v = (aux_sym_1914 v : ℂ) := by
  simp only [dotProduct, aux_sym_1914, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem eq_of_matrix_complex_lem_207 (s : Fin R → AuxStruct22 N) (c : Matrix (Fin R) (Fin R) ℂ) (η : AuxStruct22 N) :
    star η ⬝ᵥ matrixComplexSumDef_7 s c *ᵥ η = star (fun i => star η ⬝ᵥ s i) ⬝ᵥ c *ᵥ fun i => star η ⬝ᵥ s i := by
  simp only [matrixComplexSumDef_7, sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h : (∑ x, η x * star (s i x)) = ∑ x, star (s i x) * η x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem aux_eq_lem_3686 (w : AuxStruct22 n) : aux_sym_1914 w = (star w ⬝ᵥ w).re := by
  rw [complex_eq_lem_290, Complex.ofReal_re]

private theorem matrix_complex_eq_lem_12 (w : AuxStruct22 n) : aux_sym_1413 (1 : Matrix (Fin n) (Fin n) ℂ) w = aux_sym_1914 w := by
  rw [aux_sym_1413, one_mulVec, aux_eq_lem_3686]

private theorem of_matrix_complex_lem_32 (s : Fin R → AuxStruct22 N) {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) :
    (matrixComplexSumDef_7 s c).IsHermitian := by
  unfold matrixComplexSumDef_7 IsHermitian
  rw [conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hc.apply i k]

private theorem aux_lem_30587 (y : AuxStruct22 N) : (matrixComplexDef_23 y).IsHermitian := by
  unfold matrixComplexDef_23 IsHermitian
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private theorem eq_of_matrix_complex_lem_198 {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian) (u v : AuxStruct22 N) :
    star v ⬝ᵥ E *ᵥ u = star (star u ⬝ᵥ E *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, hE.eq, dotProduct_mulVec]

private theorem eq_zero_of_matrix_complex_lem_8 {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian)
    (h : ∀ v : AuxStruct22 N, (star v ⬝ᵥ E *ᵥ v).re = 0) : E = 0 := by
  have aux_sym_8919 : ∀ u v : AuxStruct22 N, (star u ⬝ᵥ E *ᵥ v).re = 0 := by
    intro u v
    have h1 := h (u + v)
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re, h u, h v] at h1
    rw [eq_of_matrix_complex_lem_198 hE u v, Complex.star_def, Complex.conj_re] at h1
    linarith
  have aux_sym_3246 : ∀ u v : AuxStruct22 N, star u ⬝ᵥ E *ᵥ v = 0 := by
    intro u v
    have h2 := aux_sym_8919 u (Complex.I • v)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    refine Complex.ext (aux_sym_8919 u v) ?_
    simpa using h2
  ext i j
  have h3 := aux_sym_3246 (Pi.single i 1) (Pi.single j 1)
  simpa using h3

private theorem aux_eq_zero_lem_1685 {y : AuxStruct22 N} (hy : aux_sym_1914 y = 1) (v : AuxStruct22 N) :
    star y ⬝ᵥ matrixComplexDef_23 y *ᵥ v = 0 := by
  rw [matrixComplexDef_23, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    complex_eq_lem_290, hy]
  simp

private theorem eq_of_matrix_complex_lem_45 (y : AuxStruct22 N) (D : Matrix (Fin N) (Fin N) ℂ) (v : AuxStruct22 N) :
    star v ⬝ᵥ (matrixComplexDef_23 y * D * matrixComplexDef_23 y) *ᵥ v = star (matrixComplexDef_23 y *ᵥ v) ⬝ᵥ D *ᵥ (matrixComplexDef_23 y *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (aux_lem_30587 y).eq]

private theorem eq_zero_of_matrix_complex_lem_13 {c : Matrix (Fin R) (Fin R) ℂ} {y : AuxStruct22 N} {s : Fin R → AuxStruct22 N}
    {b : Fin n → AuxStruct22 N} (hy : aux_sym_1914 y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : AuxStruct22 N, ξ ⬝ᵥ y = 0 → aux_sym_1914 (fun j => ξ ⬝ᵥ b j) = aux_sym_1413 c fun i => ξ ⬝ᵥ s i) :
    matrixComplexDef_23 y * (matrixComplexSumDef_7 b 1 - matrixComplexSumDef_7 s c) * matrixComplexDef_23 y = 0 := by
  refine eq_zero_of_matrix_complex_lem_8 ?_ fun v => ?_
  · have hD : (matrixComplexSumDef_7 b 1 - matrixComplexSumDef_7 s c).IsHermitian :=
      (of_matrix_complex_lem_32 b isHermitian_one).sub (of_matrix_complex_lem_32 s hc)
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, (aux_lem_30587 y).eq, hD.eq, Matrix.mul_assoc]
  · rw [eq_of_matrix_complex_lem_45]
    set η := matrixComplexDef_23 y *ᵥ v
    have hη : star η ⬝ᵥ y = 0 := by
      rw [star_dotProduct, aux_eq_zero_lem_1685 hy, star_zero]
    have h := hb (star η) hη
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, eq_of_matrix_complex_lem_207, eq_of_matrix_complex_lem_207]
    rw [aux_eq_lem_3686] at h
    simp only [aux_sym_1413, one_mulVec] at h ⊢
    linarith

private theorem sum_eq_lem_385 (b : Fin n → AuxStruct22 N) :
    matrixComplexSumDef_7 b 1 = ∑ j, vecMulVec (b j) (star (b j)) := by
  simp [matrixComplexSumDef_7, one_apply, ite_smul]

private theorem eq_of_matrix_complex_lem_97 {H : Matrix (Fin N) (Fin N) ℂ} {y : AuxStruct22 N} (h_step_26561 : H *ᵥ y = 0) :
    H * matrixComplexDef_23 y = H := by
  rw [matrixComplexDef_23, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, h_step_26561]
  simp

private theorem eq_of_matrix_complex_lem_114 {H : Matrix (Fin N) (Fin N) ℂ} {y : AuxStruct22 N} (hH : H.IsHermitian)
    (h_step_26561 : H *ᵥ y = 0) : matrixComplexDef_23 y * H = H := by
  have h : star y ᵥ* H = 0 := by
    rw [← hH.eq, ← star_mulVec, h_step_26561, star_zero]
  rw [matrixComplexDef_23, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, h]
  simp

private theorem aux_eq_lem_14806 (y v : AuxStruct22 N) : matrixComplexDef_23 y *ᵥ v = v - (star y ⬝ᵥ v) • y := by
  rw [matrixComplexDef_23, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp

theorem trace_sum_eq_of_matrix_lem_3 {N R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {c : Matrix (Fin R) (Fin R) ℂ}
    {y : AuxStruct22 N} {s : Fin R → AuxStruct22 N} {b : Fin n → AuxStruct22 N} (hy : aux_sym_1914 y = 1) (hH : H.IsHermitian)
    (h_step_26561 : H *ᵥ y = 0) (hc : c.IsHermitian)
    (hb : ∀ ξ : AuxStruct22 N, ξ ⬝ᵥ y = 0 → aux_sym_1914 (fun j => ξ ⬝ᵥ b j) = aux_sym_1413 c fun i => ξ ⬝ᵥ s i) :
    ∑ j, aux_sym_1413 H (b j) = (H * matrixComplexSumDef_7 s c).trace.re := by
  have hsum : ∑ j, aux_sym_1413 H (b j) = (H * matrixComplexSumDef_7 b 1).trace.re := by
    rw [sum_eq_lem_385, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aux_sym_1413, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have aux_sym_6647 := eq_zero_of_matrix_complex_lem_13 hy hc hb
  have aux_sym_6778 : (H * (matrixComplexSumDef_7 b 1 - matrixComplexSumDef_7 s c)).trace = 0 := by
    calc (H * (matrixComplexSumDef_7 b 1 - matrixComplexSumDef_7 s c)).trace
        = (matrixComplexDef_23 y * (H * matrixComplexDef_23 y * (matrixComplexSumDef_7 b 1 - matrixComplexSumDef_7 s c))).trace := by
          rw [eq_of_matrix_complex_lem_97 h_step_26561, ← Matrix.mul_assoc, eq_of_matrix_complex_lem_114 hH h_step_26561]
      _ = (H * (matrixComplexDef_23 y * (matrixComplexSumDef_7 b 1 - matrixComplexSumDef_7 s c) * matrixComplexDef_23 y)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [aux_sym_6647, Matrix.mul_zero, trace_zero]
  rw [hsum]
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at aux_sym_6778
  rw [aux_sym_6778]

private theorem aux_eq_lem_15407 (hG : sum_aux_7) {y : AuxStruct22 N} (hy : aux_sym_1914 y = 1) (b : Fin n → AuxStruct22 N) :
    aux_decl_156 (Fin.cons y b : Fin (n + 1) → AuxStruct22 N) = aux_decl_156 (N := N) fun j => matrixComplexDef_23 y *ᵥ b j := by
  have h_step_17688 : star y ⬝ᵥ y = 1 := by rw [complex_eq_lem_290, hy, Complex.ofReal_one]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a k =>
    if a = k then 1 else if k = 0 then -((Fin.cons 0 fun j => star y ⬝ᵥ b j : Fin (n + 1) → ℂ) a) else 0
  have aux_sym_10077 : (fun a => ∑ k, M a k • (Fin.cons y b : Fin (n + 1) → AuxStruct22 N) k) =
      Fin.cons y fun j => matrixComplexDef_23 y *ᵥ b j := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [M]
    · simp [M, Fin.sum_univ_succ, Fin.succ_ne_zero, aux_eq_lem_14806, Fin.succ_inj, sub_eq_neg_add]
  have aux_sym_6395 : M.det = 1 := by
    have hsub : M.submatrix Fin.succ Fin.succ = 1 := by
      ext a k
      simp [M, one_apply, Fin.succ_inj, Fin.succ_ne_zero]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, det_one]
    simp [M, (Fin.succ_ne_zero _).symm]
  have aux_sym_3318 := ((hG N (n + 1)).1 (Fin.cons y b)).2.2 M
  rw [aux_sym_10077, aux_sym_6395, norm_one, one_pow, one_mul] at aux_sym_3318
  rw [← aux_sym_3318, aux_decl_156, aux_decl_156, det_succ_row_zero, Fin.sum_univ_succ]
  have h_step_32509 : ∀ j, star y ⬝ᵥ matrixComplexDef_23 y *ᵥ b j = 0 := fun j => aux_eq_zero_lem_1685 hy _
  simp [h_step_17688, h_step_32509]
  rfl

private theorem aux_eq_lem_3608 (hG : sum_aux_7) (B : Fin n → AuxStruct22 N) :
    matrixDetComplexDef_35 n (matrixComplexSumDef_7 B 1) = aux_decl_156 B := by
  set A : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l j => B j l
  have hA : matrixComplexSumDef_7 B 1 = A * Aᴴ := by
    rw [sum_eq_lem_385]
    ext l m
    simp [A, mul_apply, vecMulVec_apply, Matrix.sum_apply]
  have h_step_19501 : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖aux_sym_14 B α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext a k
      simp [mul_apply]
    have hm : aux_sym_14 B α = (A.submatrix α id).det := by
      rw [aux_sym_14, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, hm, Complex.star_def, Complex.mul_conj']
    norm_cast
  have h_step_34820 := ((hG N n).1 B).1
  rw [matrixDetComplexDef_35, hA]
  simp only [h_step_19501]
  have h_step_36865 : (∑ α, ‖aux_sym_14 B α‖ ^ 2) = aux_sym_1914 (aux_sym_14 B) := rfl
  rw [h_step_36865, ← h_step_34820]
  have hpos : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem eq_of_matrix_complex_lem_25 {N R n : ℕ} (hG : sum_aux_7) {c : Matrix (Fin R) (Fin R) ℂ}
    {y : AuxStruct22 N} {s : Fin R → AuxStruct22 N} {b : Fin n → AuxStruct22 N} (hy : aux_sym_1914 y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : AuxStruct22 N, ξ ⬝ᵥ y = 0 → aux_sym_1914 (fun j => ξ ⬝ᵥ b j) = aux_sym_1413 c fun i => ξ ⬝ᵥ s i) :
    aux_decl_156 (Fin.cons y b : Fin (n + 1) → AuxStruct22 N) = matrixDetComplexDef_35 n (matrixComplexDef_23 y * matrixComplexSumDef_7 s c * matrixComplexDef_23 y) := by
  have aux_sym_6647 := eq_zero_of_matrix_complex_lem_13 hy hc hb
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at aux_sym_6647
  have hP : matrixComplexDef_23 y * matrixComplexSumDef_7 b 1 * matrixComplexDef_23 y = matrixComplexSumDef_7 (fun j => matrixComplexDef_23 y *ᵥ b j) 1 := by
    rw [sum_eq_lem_385, sum_eq_lem_385, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have aux_sym_6589 : star (b j) ᵥ* matrixComplexDef_23 y = star (matrixComplexDef_23 y *ᵥ b j) := by
      rw [star_mulVec, (aux_lem_30587 y).eq]
    rw [mul_vecMulVec, vecMulVec_mul, aux_sym_6589]
  rw [← aux_sym_6647, hP, aux_eq_lem_3608 hG, aux_eq_lem_15407 hG hy]

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMatrixNs5
