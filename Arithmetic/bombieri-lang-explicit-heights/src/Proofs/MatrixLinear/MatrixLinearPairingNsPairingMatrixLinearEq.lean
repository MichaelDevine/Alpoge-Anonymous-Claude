import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2760MatrixSumMatrix

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearPairingNs

open Arithmetic2.Hyperbolic

private lemma matrix_linear_eq_of_norm_lem_10 {a : ℂ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  have h := Complex.conj_mul' a
  rw [ha] at h
  simpa using h

private lemma matrix_norm_eq_lem_8 {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [mul_comm]; exact matrix_linear_eq_of_norm_lem_10 ha

theorem norm_eq_of_matrix_lem_16 {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (V : Space2 N) :
    convexMeasureDef_116 H (a • V) = ‖a‖ ^ 2 * convexMeasureDef_116 H V := by
  unfold convexMeasureDef_116
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul]
  have h : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star a = (starRingEnd ℂ) a from rfl, Complex.mul_conj']; push_cast; ring
  rw [smul_eq_mul, h, Complex.re_ofReal_mul]

theorem matrix_linear_eq_of_matrix_norm_lem {N R : ℕ} (s : Fin R → Space2 N) (c : Matrix (Fin R) (Fin R) ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    matrixSumMatrixDef_8 (fun i => a • s i) c = matrixSumMatrixDef_8 s c := by
  unfold matrixSumMatrixDef_8
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := matrix_norm_eq_lem_8 ha
  calc a * s k l * (star a * star (s i m)) = (a * star a) * (s k l * star (s i m)) := by ring
    _ = s k l * star (s i m) := by rw [h, one_mul]

theorem matrix_linear_eq_of_norm_lem_18 {N : ℕ} (y : Space2 N) {a : ℂ} (ha : ‖a‖ = 1) : matrixDef_116 (a • y) = matrixDef_116 y := by
  unfold matrixDef_116
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := matrix_norm_eq_lem_8 ha
  calc a * y l * (star a * star (y m)) = (a * star a) * (y l * star (y m)) := by ring
    _ = y l * star (y m) := by rw [h, one_mul]

theorem mvpoly_poly_eq_lem_864 {N e : ℕ} {p : MvPolynomial (Fin N) ℂ} (hp : p.IsHomogeneous e) (a : ℂ)
    (y : Space2 N) : MvPolynomial.eval (a • y) p = a ^ e * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

section Pairing

variable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)

private lemma matrix_linear_eq_lem_12256 (V W : Space2 N) :
    star (V + W) ⬝ᵥ H *ᵥ (V + W) =
      star V ⬝ᵥ H *ᵥ V + star V ⬝ᵥ H *ᵥ W + star W ⬝ᵥ H *ᵥ V + star W ⬝ᵥ H *ᵥ W := by
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

private lemma matrix_linear_eq_lem_6720 (a : ℂ) (V W : Space2 N) :
    star (a • V) ⬝ᵥ H *ᵥ W = star a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

private lemma matrix_linear_eq_lem_3592 (a : ℂ) (V W : Space2 N) :
    star V ⬝ᵥ H *ᵥ (a • W) = a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma matrix_linear_eq_of_matrix_lem_760 {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V W : Space2 N) :
    star W ⬝ᵥ H *ᵥ V = star (star V ⬝ᵥ H *ᵥ W) := by
  simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : star (H i j) = H j i := by
    have := congrFun (congrFun hH j) i
    rw [conjTranspose_apply] at this
    exact this
  rw [← h]; ring

private lemma matrix_linear_eq_zero_of_matrix_lem_40 {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V : Space2 N) :
    (star V ⬝ᵥ H *ᵥ V).im = 0 := by
  have h := matrix_linear_eq_of_matrix_lem_760 hH V V
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private lemma matrix_linear_eq_zero_of_matrix_lem_70 {H : Matrix (Fin N) (Fin N) ℂ} (hQ : ∀ V : Space2 N, star V ⬝ᵥ H *ᵥ V = 0)
    (V W : Space2 N) : star V ⬝ᵥ H *ᵥ W = 0 := by
  have h1 := matrix_linear_eq_lem_12256 H V W
  have h2 := matrix_linear_eq_lem_12256 H V (I • W)
  rw [hQ, hQ, hQ] at h1
  rw [hQ, hQ, hQ, matrix_linear_eq_lem_6720, matrix_linear_eq_lem_3592] at h2
  have hs : star I = -I := by simp
  rw [hs] at h2
  have key : (2 * I) * (star V ⬝ᵥ H *ᵥ W) = 0 := by linear_combination (-I) * h1 - h2
  rcases mul_eq_zero.1 key with h | h
  · exfalso; simp at h
  · exact h

private lemma matrix_linear_eq_lem_7650 (i j : Fin N) :
    H i j = star (Pi.single i (1 : ℂ) : Space2 N) ⬝ᵥ H *ᵥ (Pi.single j 1 : Space2 N) := by
  rw [mulVec_single]
  simp [dotProduct, Pi.single_apply]

end Pairing

theorem matrix_linear_eq_of_matrix_lem_1432 {N : ℕ} {H₁ H₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h : ∀ V, convexMeasureDef_116 H₁ V = convexMeasureDef_116 H₂ V) : H₁ = H₂ := by
  have hD : (H₁ - H₂).IsHermitian := h₁.sub h₂
  have hQ : ∀ V : Space2 N, star V ⬝ᵥ (H₁ - H₂) *ᵥ V = 0 := by
    intro V
    apply Complex.ext
    · have := h V
      unfold convexMeasureDef_116 at this
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, this, sub_self, Complex.zero_re]
    · rw [matrix_linear_eq_zero_of_matrix_lem_40 hD, Complex.zero_im]
  rw [← sub_eq_zero]
  ext i j
  rw [matrix_linear_eq_lem_7650 (H₁ - H₂) i j, matrix_linear_eq_zero_of_matrix_lem_70 hQ, Matrix.zero_apply]

theorem matrix_linear_eq_zero_of_matrix_lem_56 {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {y : Space2 N}
    (hH : H.IsHermitian) (h : ∀ (V : Space2 N) (a : ℂ), convexMeasureDef_116 H (V + a • y) = convexMeasureDef_116 H V) : H *ᵥ y = 0 := by
  have hy : convexMeasureDef_116 H y = 0 := by
    have := h 0 1
    rw [zero_add, one_smul] at this
    rw [this]; simp [convexMeasureDef_116]
  have key : ∀ (V : Space2 N) (a : ℂ), (a * (star V ⬝ᵥ H *ᵥ y)).re = 0 := by
    intro V a
    have e := h V a
    unfold convexMeasureDef_116 at e hy
    rw [matrix_linear_eq_lem_12256, matrix_linear_eq_lem_6720, matrix_linear_eq_lem_3592, matrix_linear_eq_lem_6720, matrix_linear_eq_lem_3592,
      matrix_linear_eq_of_matrix_lem_760 hH V y] at e
    simp only [Complex.add_re] at e
    have core_arithmetic_eq_of_has_deriv_lem_2 : (star a * (a * (star y ⬝ᵥ H *ᵥ y))).re = 0 := by
      rw [← mul_assoc, show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by
        rw [show star a = (starRingEnd ℂ) a from rfl, Complex.conj_mul']; push_cast; ring,
        Complex.re_ofReal_mul, hy, mul_zero]
    have hc : (star a * star (star V ⬝ᵥ H *ᵥ y)).re = (a * (star V ⬝ᵥ H *ᵥ y)).re := by
      rw [← star_mul', Complex.star_def, Complex.conj_re]
    linarith
  have hw : ∀ V : Space2 N, star V ⬝ᵥ H *ᵥ y = 0 := by
    intro V
    have h1 := key V 1
    have h2 := key V I
    rw [one_mul] at h1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h2
    exact Complex.ext (by rw [Complex.zero_re]; exact h1) (by rw [Complex.zero_im]; linarith)
  ext i
  have := hw (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using this

private lemma core_arithmetic_ne_zero_lem_284 {N : ℕ} (y : Space2 N) : star y ⬝ᵥ y = ((matrixNormSumDef y : ℝ) : ℂ) := by
  simp only [dotProduct, matrixNormSumDef, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (y i) = (starRingEnd ℂ) (y i) from rfl, Complex.conj_mul']

private lemma matrix_linear_eq_zero_lem_536 {N : ℕ} {y : Space2 N} (hy : matrixNormSumDef y = 1) : matrixDef_116 y *ᵥ y = 0 := by
  unfold matrixDef_116
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, core_arithmetic_ne_zero_lem_284, hy]
  ext l
  simp

private lemma matrix_eq_lem_1276 {N : ℕ} (y : Space2 N) : (matrixDef_116 y)ᴴ = matrixDef_116 y := by
  unfold matrixDef_116
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private lemma matrix_eq_lem_2664 {N R : ℕ} (s : Fin R → Space2 N) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixSumMatrixDef_8 s c = Matrix.of (fun l k => s k l) * cᵀ * (Matrix.of (fun l k => s k l))ᴴ := by
  ext l m
  simp only [matrixSumMatrixDef_8, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    mul_apply, of_apply, transpose_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem matrix_eq_of_submodule_lem_12 {N n R : ℕ} {y : Space2 N} {s : Fin R → Space2 N} {V : Fin n → Space2 N}
    (hy : matrixNormSumDef y = 1) (hs : ∀ i, s i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space2 N))) :
    ∃ U : Matrix (Fin N) (Fin n) ℂ, ∃ M : Matrix (Fin R) (Fin n) ℂ, ∀ c : Matrix (Fin R) (Fin R) ℂ,
      matrixDef_116 y * matrixSumMatrixDef_8 s c * matrixDef_116 y = U * (Mᴴ * cᵀ * M) * Uᴴ := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs i)
  set P := matrixDef_116 y with h_step_hyp_50862
  have hPs : ∀ k, P *ᵥ s k = ∑ a, g k a.succ • P *ᵥ V a := by
    intro k
    rw [← hg k, mulVec_sum, Fin.sum_univ_succ]
    simp only [mulVec_smul, Fin.cons_zero, Fin.cons_succ]
    rw [h_step_hyp_50862, matrix_linear_eq_zero_lem_536 hy, smul_zero, zero_add]
  refine ⟨Matrix.of fun l a => (P *ᵥ V a) l, Matrix.of fun i a => star (g i a.succ), fun c => ?_⟩
  set S : Matrix (Fin N) (Fin R) ℂ := Matrix.of fun l k => s k l
  set U : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l a => (P *ᵥ V a) l
  set M : Matrix (Fin R) (Fin n) ℂ := Matrix.of fun i a => star (g i a.succ)
  have h_step_hyp_36616 : P * S = U * Mᴴ := by
    ext l k
    have := congrFun (hPs k) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_apply, S, U, M, of_apply, conjTranspose_apply, star_star]
    rw [show (∑ m, P l m * s k m) = (P *ᵥ s k) l from rfl, this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hSP : Sᴴ * P = M * Uᴴ := by
    have := congrArg conjTranspose h_step_hyp_36616
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h_step_hyp_50862, matrix_eq_lem_1276,
      ← h_step_hyp_50862] at this
  rw [matrix_eq_lem_2664]
  calc P * (S * cᵀ * Sᴴ) * P = (P * S) * cᵀ * (Sᴴ * P) := by simp only [Matrix.mul_assoc]
    _ = U * (Mᴴ * cᵀ * M) * Uᴴ := by rw [h_step_hyp_36616, hSP]; simp only [Matrix.mul_assoc]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearPairingNs
