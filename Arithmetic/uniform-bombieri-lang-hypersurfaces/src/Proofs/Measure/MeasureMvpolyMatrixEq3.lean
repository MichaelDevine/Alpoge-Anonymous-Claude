import Proofs.General.AuxLemmas407
import Proofs.Matrix.MatrixDetComplex4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMvpolyNs23

open aux_sym_5167.AuxNs5459

private lemma eq_of_complex_norm_lem_11 {a : ℂ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  have h := Complex.conj_mul' a
  rw [ha] at h
  simpa using h

private lemma eq_of_complex_norm_lem_28 {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [mul_comm]; exact eq_of_complex_norm_lem_11 ha

theorem norm_eq_of_matrix_complex_lem_2 {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (V : AuxStruct22 N) :
    aux_sym_1413 H (a • V) = ‖a‖ ^ 2 * aux_sym_1413 H V := by
  unfold aux_sym_1413
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul]
  have h : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star a = (starRingEnd ℂ) a from rfl, Complex.mul_conj']; push_cast; ring
  rw [smul_eq_mul, h, Complex.re_ofReal_mul]

theorem eq_of_matrix_complex_lem_68 {N R : ℕ} (s : Fin R → AuxStruct22 N) (c : Matrix (Fin R) (Fin R) ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    matrixComplexSumDef_7 (fun i => a • s i) c = matrixComplexSumDef_7 s c := by
  unfold matrixComplexSumDef_7
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := eq_of_complex_norm_lem_28 ha
  calc a * s k l * (star a * star (s i m)) = (a * star a) * (s k l * star (s i m)) := by ring
    _ = s k l * star (s i m) := by rw [h, one_mul]

theorem eq_of_complex_norm_lem_23 {N : ℕ} (y : AuxStruct22 N) {a : ℂ} (ha : ‖a‖ = 1) : matrixComplexDef_23 (a • y) = matrixComplexDef_23 y := by
  unfold matrixComplexDef_23
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := eq_of_complex_norm_lem_28 ha
  calc a * y l * (star a * star (y m)) = (a * star a) * (y l * star (y m)) := by ring
    _ = y l * star (y m) := by rw [h, one_mul]

theorem eval_eq_lem_43 {N e : ℕ} {p : MvPolynomial (Fin N) ℂ} (hp : p.IsHomogeneous e) (a : ℂ)
    (y : AuxStruct22 N) : MvPolynomial.eval (a • y) p = a ^ e * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

section Pairing

variable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)

private lemma aux_lem_29032 (V W : AuxStruct22 N) :
    star (V + W) ⬝ᵥ H *ᵥ (V + W) =
      star V ⬝ᵥ H *ᵥ V + star V ⬝ᵥ H *ᵥ W + star W ⬝ᵥ H *ᵥ V + star W ⬝ᵥ H *ᵥ W := by
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

private lemma eq_of_complex_lem_512 (a : ℂ) (V W : AuxStruct22 N) :
    star (a • V) ⬝ᵥ H *ᵥ W = star a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

private lemma eq_of_complex_lem_269 (a : ℂ) (V W : AuxStruct22 N) :
    star V ⬝ᵥ H *ᵥ (a • W) = a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma eq_of_matrix_complex_lem_165 {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V W : AuxStruct22 N) :
    star W ⬝ᵥ H *ᵥ V = star (star V ⬝ᵥ H *ᵥ W) := by
  simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : star (H i j) = H j i := by
    have := congrFun (congrFun hH j) i
    rw [conjTranspose_apply] at this
    exact this
  rw [← h]; ring

private lemma eq_zero_of_matrix_complex_lem_10 {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V : AuxStruct22 N) :
    (star V ⬝ᵥ H *ᵥ V).im = 0 := by
  have h := eq_of_matrix_complex_lem_165 hH V V
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private lemma eq_zero_of_matrix_complex_lem_20 {H : Matrix (Fin N) (Fin N) ℂ} (hQ : ∀ V : AuxStruct22 N, star V ⬝ᵥ H *ᵥ V = 0)
    (V W : AuxStruct22 N) : star V ⬝ᵥ H *ᵥ W = 0 := by
  have h1 := aux_lem_29032 H V W
  have h2 := aux_lem_29032 H V (I • W)
  rw [hQ, hQ, hQ] at h1
  rw [hQ, hQ, hQ, eq_of_complex_lem_512, eq_of_complex_lem_269] at h2
  have hs : star I = -I := by simp
  rw [hs] at h2
  have key : (2 * I) * (star V ⬝ᵥ H *ᵥ W) = 0 := by linear_combination (-I) * h1 - h2
  rcases mul_eq_zero.1 key with h | h
  · exfalso; simp at h
  · exact h

private lemma complex_eq_lem_407 (i j : Fin N) :
    H i j = star (Pi.single i (1 : ℂ) : AuxStruct22 N) ⬝ᵥ H *ᵥ (Pi.single j 1 : AuxStruct22 N) := by
  rw [mulVec_single]
  simp [dotProduct, Pi.single_apply]

end Pairing

theorem eq_of_matrix_complex_lem_293 {N : ℕ} {H₁ H₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h : ∀ V, aux_sym_1413 H₁ V = aux_sym_1413 H₂ V) : H₁ = H₂ := by
  have hD : (H₁ - H₂).IsHermitian := h₁.sub h₂
  have hQ : ∀ V : AuxStruct22 N, star V ⬝ᵥ (H₁ - H₂) *ᵥ V = 0 := by
    intro V
    apply Complex.ext
    · have := h V
      unfold aux_sym_1413 at this
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, this, sub_self, Complex.zero_re]
    · rw [eq_zero_of_matrix_complex_lem_10 hD, Complex.zero_im]
  rw [← sub_eq_zero]
  ext i j
  rw [complex_eq_lem_407 (H₁ - H₂) i j, eq_zero_of_matrix_complex_lem_20 hQ, Matrix.zero_apply]

theorem eq_zero_of_matrix_complex_lem_17 {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {y : AuxStruct22 N}
    (hH : H.IsHermitian) (h : ∀ (V : AuxStruct22 N) (a : ℂ), aux_sym_1413 H (V + a • y) = aux_sym_1413 H V) : H *ᵥ y = 0 := by
  have hy : aux_sym_1413 H y = 0 := by
    have := h 0 1
    rw [zero_add, one_smul] at this
    rw [this]; simp [aux_sym_1413]
  have key : ∀ (V : AuxStruct22 N) (a : ℂ), (a * (star V ⬝ᵥ H *ᵥ y)).re = 0 := by
    intro V a
    have e := h V a
    unfold aux_sym_1413 at e hy
    rw [aux_lem_29032, eq_of_complex_lem_512, eq_of_complex_lem_269, eq_of_complex_lem_512, eq_of_complex_lem_269,
      eq_of_matrix_complex_lem_165 hH V y] at e
    simp only [Complex.add_re] at e
    have aux_sym_8919 : (star a * (a * (star y ⬝ᵥ H *ᵥ y))).re = 0 := by
      rw [← mul_assoc, show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by
        rw [show star a = (starRingEnd ℂ) a from rfl, Complex.conj_mul']; push_cast; ring,
        Complex.re_ofReal_mul, hy, mul_zero]
    have hc : (star a * star (star V ⬝ᵥ H *ᵥ y)).re = (a * (star V ⬝ᵥ H *ᵥ y)).re := by
      rw [← star_mul', Complex.star_def, Complex.conj_re]
    linarith
  have hw : ∀ V : AuxStruct22 N, star V ⬝ᵥ H *ᵥ y = 0 := by
    intro V
    have h1 := key V 1
    have h2 := key V I
    rw [one_mul] at h1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h2
    exact Complex.ext (by rw [Complex.zero_re]; exact h1) (by rw [Complex.zero_im]; linarith)
  ext i
  have := hw (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using this

private lemma complex_eq_lem_290 {N : ℕ} (y : AuxStruct22 N) : star y ⬝ᵥ y = ((aux_sym_1914 y : ℝ) : ℂ) := by
  simp only [dotProduct, aux_sym_1914, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (y i) = (starRingEnd ℂ) (y i) from rfl, Complex.conj_mul']

private lemma aux_eq_zero_lem_728 {N : ℕ} {y : AuxStruct22 N} (hy : aux_sym_1914 y = 1) : matrixComplexDef_23 y *ᵥ y = 0 := by
  unfold matrixComplexDef_23
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, complex_eq_lem_290, hy]
  ext l
  simp

private lemma aux_eq_lem_6855 {N : ℕ} (y : AuxStruct22 N) : (matrixComplexDef_23 y)ᴴ = matrixComplexDef_23 y := by
  unfold matrixComplexDef_23
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private lemma matrix_eq_of_complex_lem_20 {N R : ℕ} (s : Fin R → AuxStruct22 N) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixComplexSumDef_7 s c = Matrix.of (fun l k => s k l) * cᵀ * (Matrix.of (fun l k => s k l))ᴴ := by
  ext l m
  simp only [matrixComplexSumDef_7, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    mul_apply, of_apply, transpose_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem matrix_complex_eq_of_submodule_lem_2 {N n R : ℕ} {y : AuxStruct22 N} {s : Fin R → AuxStruct22 N} {V : Fin n → AuxStruct22 N}
    (hy : aux_sym_1914 y = 1) (hs : ∀ i, s i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → AuxStruct22 N))) :
    ∃ U : Matrix (Fin N) (Fin n) ℂ, ∃ M : Matrix (Fin R) (Fin n) ℂ, ∀ c : Matrix (Fin R) (Fin R) ℂ,
      matrixComplexDef_23 y * matrixComplexSumDef_7 s c * matrixComplexDef_23 y = U * (Mᴴ * cᵀ * M) * Uᴴ := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs i)
  set P := matrixComplexDef_23 y with h_step_45036
  have hPs : ∀ k, P *ᵥ s k = ∑ a, g k a.succ • P *ᵥ V a := by
    intro k
    rw [← hg k, mulVec_sum, Fin.sum_univ_succ]
    simp only [mulVec_smul, Fin.cons_zero, Fin.cons_succ]
    rw [h_step_45036, aux_eq_zero_lem_728 hy, smul_zero, zero_add]
  refine ⟨Matrix.of fun l a => (P *ᵥ V a) l, Matrix.of fun i a => star (g i a.succ), fun c => ?_⟩
  set S : Matrix (Fin N) (Fin R) ℂ := Matrix.of fun l k => s k l
  set U : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l a => (P *ᵥ V a) l
  set M : Matrix (Fin R) (Fin n) ℂ := Matrix.of fun i a => star (g i a.succ)
  have h_step_32314 : P * S = U * Mᴴ := by
    ext l k
    have := congrFun (hPs k) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_apply, S, U, M, of_apply, conjTranspose_apply, star_star]
    rw [show (∑ m, P l m * s k m) = (P *ᵥ s k) l from rfl, this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hSP : Sᴴ * P = M * Uᴴ := by
    have := congrArg conjTranspose h_step_32314
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h_step_45036, aux_eq_lem_6855,
      ← h_step_45036] at this
  rw [matrix_eq_of_complex_lem_20]
  calc P * (S * cᵀ * Sᴴ) * P = (P * S) * cᵀ * (Sᴴ * P) := by simp only [Matrix.mul_assoc]
    _ = U * (Mᴴ * cᵀ * M) * Uᴴ := by rw [h_step_32314, hSP]; simp only [Matrix.mul_assoc]

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MeasureMvpolyNs23
