import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2760MatrixSumMatrix
import Proofs.ConvexMeasure.ConvexMeasureNs284CoreArithmeticNe
import Proofs.MatrixLinear.MatrixLinearNs452MatrixEq824
import Proofs.ConvexMeasure.ConvexMeasureNs800NcardAbsLt
import Proofs.MatrixLinear.MatrixLinearPairingNsPairingMatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2668NormLe1054
import Proofs.MatrixLinear.MatrixLinearNs2502SumEq682

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs284
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs452
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs800
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearPairingNs
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs2668
open Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.MatrixLinearNs882.MatrixLinearNs2502

private def sqrtNormDef {P : ℕ} (u : Space2 P) : Space2 P := ((Real.sqrt (matrixNormSumDef u))⁻¹ : ℂ) • u

private theorem norm_le_lem_182 {P : ℕ} (a : ℂ) (u : Space2 P) : matrixNormSumDef (a • u) = ‖a‖ ^ 2 * matrixNormSumDef u := by
  unfold matrixNormSumDef
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem polynomial_rings_lt_lem_202 {P : ℕ} {u : Space2 P} (hu : u ≠ 0) : 0 < matrixNormSumDef u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  unfold matrixNormSumDef
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem matrix_linear_eq_lem_6276 {P : ℕ} {u : Space2 P} (hu : u ≠ 0) : matrixNormSumDef (sqrtNormDef u) = 1 := by
  have hp := polynomial_rings_lt_lem_202 hu
  unfold sqrtNormDef
  rw [norm_le_lem_182, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem sqrt_eq_lem_32 {P : ℕ} {u : Space2 P} (hu : u ≠ 0) :
    u = (Real.sqrt (matrixNormSumDef u) : ℂ) • sqrtNormDef u := by
  have hs : (Real.sqrt (matrixNormSumDef u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (polynomial_rings_lt_lem_202 hu)).ne'
  unfold sqrtNormDef
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem matrix_linear_eq_of_norm_lem_14 {P : ℕ} (u : Space2 P) {a : ℂ} (ha : ‖a‖ = 1) :
    sqrtNormDef (a • u) = a • sqrtNormDef u := by
  unfold sqrtNormDef
  rw [norm_le_lem_182, ha, one_pow, one_mul, smul_comm]

private theorem cont_eq_lem_148 {P : ℕ} {u : Space2 P} (hu : u ≠ 0) : ContinuousAt sqrtNormDef u := by
  have hc : Continuous (matrixNormSumDef (ι := Fin P)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2
  have hs : (Real.sqrt (matrixNormSumDef u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (polynomial_rings_lt_lem_202 hu)).ne'
  show ContinuousAt (fun v : Space2 P => ((Real.sqrt (matrixNormSumDef v))⁻¹ : ℂ) • v) u
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).continuousAt.inv₀ hs).smul
    continuousAt_id

private theorem norm_eq_lem_66 {N n : ℕ} (hG : CoreArithmeticStruct482) (a : ℂ) (u : Space2 N) (V : Fin n → Space2 N) :
    matrixMatrixDef_4 (Fin.cons (a • u) V : Fin (n + 1) → Space2 N) = ‖a‖ ^ 2 * matrixMatrixDef_4 (Fin.cons u V : Fin (n + 1) → Space2 N) := by
  have h := ((hG N (n + 1)).1 (Fin.cons u V : Fin (n + 1) → Space2 N)).2.2
    (Matrix.diagonal (Fin.cons a fun _ => 1))
  have hB : (fun i => ∑ j, Matrix.diagonal (Fin.cons a fun _ => (1 : ℂ)) i j •
      (Fin.cons u V : Fin (n + 1) → Space2 N) j) = (Fin.cons (a • u) V : Fin (n + 1) → Space2 N) := by
    funext i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hB, Matrix.det_diagonal, Fin.prod_univ_succ] at h
  simpa using h


private theorem mvpoly_poly_sum_eq_lem_90 {N R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N)
    (c : Space2 R) : schemes_curves_prop_lem_8 σ y c = ∑ i, c i • fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [schemes_curves_prop_lem_8, Finset.sum_apply]

private def mvpolyPolyDef_732 {N n : ℕ} (C : Pair N n) (y : Space2 N) (i : Fin C.R) : Space2 N :=
  fun l => MvPolynomial.eval y (C.field i l)

private def mvpolyPolyDef_1158 {N n : ℕ} (C : Pair N n) (y : Space2 N) (i : Fin C.R) : Space2 C.P :=
  fun a => MvPolynomial.eval y (C.value i a)

private def mvpolyPolyMatrixDef_58 {N n : ℕ} (C : Pair N n) (y : Space2 N) : Space2 C.P :=
  fun a => MvPolynomial.eval y (C.euler a)

private def IsMvpolyPolyPropPred52 {N n : ℕ} (C : Pair N n) (H : Space2 N → Fin N → Fin N → ℂ) (φ : Space2 N → ℝ)
    (y : Space2 N) (h : Matrix (Fin C.R) (Fin C.R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : Space2 C.R, m * matrixNormSumDef x ≤ (star x ⬝ᵥ h *ᵥ x).re) ∧
  (Matrix.of (H y) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C y) h).trace.re < n ∧
  Real.exp (-φ y) / matrixNormSumDef (mvpolyPolyMatrixDef_58 C y) < detSumMatrixDef n
    (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C y)) * matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C y) h * matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C y)))

private theorem convex_measure_eq_of_matrix_lem_118 {N R : ℕ} (s : Fin R → Space2 N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    matrixSumMatrixDef_8 s (c₁ + c₂) = matrixSumMatrixDef_8 s c₁ + matrixSumMatrixDef_8 s c₂ := by
  simp only [matrixSumMatrixDef_8, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem convex_measure_eq_of_matrix_lem_116 {N R : ℕ} (s : Fin R → Space2 N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixSumMatrixDef_8 s (t • c) = t • matrixSumMatrixDef_8 s c := by
  simp only [matrixSumMatrixDef_8, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem matrix_linear_eq_of_matrix_lem_1074 {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : Space2 R) :
    convexMeasureDef_116 (Sᴴ * S) w = matrixNormSumDef (S *ᵥ w) := by
  unfold convexMeasureDef_116 matrixNormSumDef
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem convex_measure_prop_of_matrix_lem_12 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem convex_measure_eq_of_matrix_lem_104 {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : Space2 R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem convex_measure_eq_of_matrix_lem_124 {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → Space2 N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * matrixSumMatrixDef_8 s (a • c₁ + b • c₂)).trace.re = a * (A * matrixSumMatrixDef_8 s c₁).trace.re + b * (A * matrixSumMatrixDef_8 s c₂).trace.re := by
  rw [convex_measure_eq_of_matrix_lem_118, convex_measure_eq_of_matrix_lem_116, convex_measure_eq_of_matrix_lem_116, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]

private theorem cont_eq_lem_56 {P : ℕ} : Continuous (matrixNormSumDef (ι := Fin P)) :=
  continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2


theorem convex_measure_eq_lem_4044 : MatrixLinearNs882 := by
  intro h_eq_hyp_4872 h_step_hyp_47220 h_step_hyp_16184 formHeight N n C δ φ hsup
  obtain ⟨h_step_hyp_22892, -, -⟩ := h_step_hyp_47220 N n C.toPair.toCone
  obtain ⟨⟨H, h_ne_zero_hyp_124, hH⟩, ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩, -, -⟩ := formHeight N n C δ φ hsup.1
  set S : Set (Space2 N) := {y ∈ C.matrix_linear_nonempty_lem_12 | matrixNormSumDef y = 1} with h_step_hyp_43226
  have hcf : ∀ y c, schemes_curves_prop_lem_8 C.field y c = ∑ i, c i • mvpolyPolyDef_732 C.toPair y i := fun y c => mvpoly_poly_sum_eq_lem_90 _ _ _
  have h_exp_le_hyp_16 : ∀ y c, schemes_curves_prop_lem_8 C.value y c = ∑ i, c i • mvpolyPolyDef_1158 C.toPair y i := fun y c => mvpoly_poly_sum_eq_lem_90 _ _ _
  have h_step_hyp_30842 : ∀ y (c : Fin n → Space2 C.R), C.mvpolyPolyCoeffDef y c =
      Fin.cons (mvpolyPolyMatrixDef_58 C.toPair y) fun j => ∑ i, c j i • mvpolyPolyDef_1158 C.toPair y i := by
    intro y c
    simp only [Pair.mvpolyPolyCoeffDef, h_exp_le_hyp_16]
    rfl
  have h_matrix_mem_hyp_2 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine matrix_linear_eq_zero_of_matrix_lem_56 ((hH y hy).1) fun V a => ?_
    have := ((polynomial_rings_eq_lem_496 y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hu0 : ∀ y ∈ S, mvpolyPolyMatrixDef_58 C.toPair y ≠ 0 := by
    rintro y ⟨hy, hy1⟩ hu
    obtain ⟨-, -, det_exists_lem_30, ⟨c, h_mem_hyp_4048, hcu⟩, -⟩ := C.fibre y hy
    have h0 : schemes_curves_prop_lem_8 C.field y c = 0 := det_exists_lem_30 c (hcu.trans hu)
    rw [h_mem_hyp_4048] at h0
    subst h0
    simp [matrixNormSumDef] at hy1
  have h_eq_hyp_2426 : ∀ y ∈ S, 0 < matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y) := fun y hy => polynomial_rings_lt_lem_202 (hu0 y hy)
  have hv1 : ∀ y ∈ S, matrixNormSumDef (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) = 1 := fun y hy => matrix_linear_eq_lem_6276 (hu0 y hy)
  have h_step_hyp_2670 : ∀ y ∈ S, ∀ ξ : Space2 C.P, ξ ⬝ᵥ sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y) = 0 → ξ ⬝ᵥ mvpolyPolyMatrixDef_58 C.toPair y = 0 := by
    intro y hy ξ hξ
    rw [sqrt_eq_lem_32 (hu0 y hy), dotProduct_smul, hξ, smul_zero]
  have h_step_hyp_9926 : ∀ y ∈ S, ∀ V : Fin n → Space2 C.P, matrixMatrixDef_4 (Fin.cons (mvpolyPolyMatrixDef_58 C.toPair y) V : Fin (n + 1) → Space2 C.P) =
      matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y) * matrixMatrixDef_4 (Fin.cons (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) V : Fin (n + 1) → Space2 C.P) := by
    intro y hy V
    have h := norm_eq_lem_66 h_eq_hyp_4872 (Real.sqrt (matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y)) : ℂ) (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) V
    rw [← sqrt_eq_lem_32 (hu0 y hy), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (h_eq_hyp_2426 y hy).le] at h
    exact h
  have det_exists_lem_30 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ d : Space2 C.R, ∑ i, d i • mvpolyPolyDef_1158 C.toPair y i = 0 →
      ∑ i, d i • mvpolyPolyDef_732 C.toPair y i = 0 := by
    intro y hy d hd
    have := (C.fibre y hy).2.2.1 d
    rw [hcf, h_exp_le_hyp_16] at this
    exact this hd
  have h_deriv_eq_hyp_6 : ∀ y ∈ S, ∃ d : Space2 C.R, ∑ i, d i • mvpolyPolyDef_1158 C.toPair y i = sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y) ∧
      Matrix.of (H y) *ᵥ ∑ i, d i • mvpolyPolyDef_732 C.toPair y i = 0 := by
    intro y hy
    obtain ⟨d, artin_galois_eq_lem_6832, h_step_hyp_42908⟩ := (C.fibre y hy.1).2.2.2.1
    rw [hcf] at artin_galois_eq_lem_6832
    rw [h_exp_le_hyp_16] at h_step_hyp_42908
    refine ⟨((Real.sqrt (matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y)))⁻¹ : ℂ) • d, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [h_step_hyp_42908]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [artin_galois_eq_lem_6832, Matrix.mulVec_smul, h_matrix_mem_hyp_2 y hy.1, smul_zero]
  have sumDef_264 : ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → Space2 C.R), y ∈ S → h.IsHermitian →
      (∀ ξ : Space2 C.P, ξ ⬝ᵥ sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y) = 0 →
        matrixNormSumDef (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyPolyDef_1158 C.toPair y i) = convexMeasureDef_116 h fun i => ξ ⬝ᵥ mvpolyPolyDef_1158 C.toPair y i) →
      ∑ j, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c j)) = (Matrix.of (H y) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair y) h).trace.re := by
    intro y hy h c hyS hh hξ
    simp only [(hH y hy).2, hcf]
    exact matrix_linear_prop_of_matrix_sum_lem_16 (hv1 y hyS) (hH y hy).1 hh (det_exists_lem_30 y hy) (h_deriv_eq_hyp_6 y hyS) hξ
  have hΓ : ∀ y ∈ S, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → Space2 C.R), h.IsHermitian →
      (∀ ξ : Space2 C.P, ξ ⬝ᵥ sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y) = 0 →
        matrixNormSumDef (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyPolyDef_1158 C.toPair y i) = convexMeasureDef_116 h fun i => ξ ⬝ᵥ mvpolyPolyDef_1158 C.toPair y i) →
      matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) = matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y) * detSumMatrixDef n (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) *
        matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair y) h * matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y))) := by
    intro y hy h c hh hξ
    rw [h_step_hyp_30842, h_step_hyp_9926 y hy, convex_measure_eq_of_matrix_lem_26 h_eq_hyp_4872 (hv1 y hy) hh hξ]
  have hconv : ∀ y ∈ S, Convex ℝ {h | h.IsHermitian ∧ IsMvpolyPolyPropPred52 C.toPair H φ y h} := by
    rintro y hyS c₁ ⟨hh₁, ⟨m₁, hm₁, h_step_hyp_55738⟩, hΦ₁, h_le_hyp_8134⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, h_step_hyp_22990⟩, hΦ₂, h_step_hyp_62650⟩ a b ha hb hab
    have hy := hyS.1
    obtain ⟨c, hc⟩ := (h_step_hyp_16184 N n C.toPair y hy).1
    have h_card_supp_le_hyp : ∀ i, mvpolyPolyDef_1158 C.toPair y i ∈ Submodule.span ℂ (Set.range
        (Fin.cons (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) fun j => ∑ k, c j k • mvpolyPolyDef_1158 C.toPair y k :
          Fin (n + 1) → Space2 C.P)) := by
      intro i
      obtain ⟨a₀, a', hwa, -⟩ := ((h_step_hyp_16184 N n C.toPair y hy).2.1 c hc).1 (Pi.single i 1)
      have hwi : schemes_curves_prop_lem_8 C.value y (Pi.single i 1) = mvpolyPolyDef_1158 C.toPair y i := by
        rw [h_exp_le_hyp_16]
        simp [Pi.single_apply]
      have h_submodule_mem_hyp_40 : mvpolyPolyMatrixDef_58 C.toPair y ∈ Submodule.span ℂ (Set.range
          (Fin.cons (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) fun j => ∑ k, c j k • mvpolyPolyDef_1158 C.toPair y k :
            Fin (n + 1) → Space2 C.P)) := by
        have h0 : sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y) ∈ Submodule.span ℂ (Set.range
            (Fin.cons (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) fun j => ∑ k, c j k • mvpolyPolyDef_1158 C.toPair y k :
              Fin (n + 1) → Space2 C.P)) := Submodule.subset_span ⟨0, by simp⟩
        have h1 := Submodule.smul_mem _ (Real.sqrt (matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y)) : ℂ) h0
        rwa [← sqrt_eq_lem_32 (hu0 y hyS)] at h1
      rw [← hwi, hwa, h_step_hyp_30842, Fin.cons_zero]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ h_submodule_mem_hyp_40)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
      simp [h_exp_le_hyp_16]
    obtain ⟨U, M, val_fld_5000⟩ := matrix_eq_of_submodule_lem_12 (hv1 y hyS) h_card_supp_le_hyp
    have hpos : 0 < Real.exp (-φ y) / matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y) := div_pos (Real.exp_pos _) (h_eq_hyp_2426 y hyS)
    refine ⟨(convex_measure_prop_of_matrix_lem_12 hh₁ a).add (convex_measure_prop_of_matrix_lem_12 hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [convex_measure_eq_of_matrix_lem_104]
      nlinarith [mul_le_mul_of_nonneg_left (h_step_hyp_55738 x) ha, mul_le_mul_of_nonneg_left (h_step_hyp_22990 x) hb]
    · show (Matrix.of (H y) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair y) (a • c₁ + b • c₂)).trace.re < n
      rw [convex_measure_eq_of_matrix_lem_124]
      have h1 : a * (Matrix.of (H y) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair y) c₁).trace.re ≤ a * n :=
        mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair y) c₂).trace.re ≤ b * n :=
        mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : Space2 C.R,
          m * matrixNormSumDef x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, h_finrank_eq_hyp_24⟩
        exact (matrix_linear_prop_of_matrix_lem_212 hc hm h_finrank_eq_hyp_24).posSemidef.transpose.conjTranspose_mul_mul_same M
      have h_step_hyp_6396 : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          detSumMatrixDef n (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) * matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair y) c *
            matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y))) = (Mᴴ * cᵀ * M).det.re * matrixMatrixDef_4 (N := C.P) (fun a l => U l a) :=
        fun c hc => by rw [val_fld_5000 c, det_eq_of_matrix_lem_84 h_eq_hyp_4872 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, h_step_hyp_55738⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, h_step_hyp_22990⟩
      have h_eq_hyp_4070 := h_step_hyp_6396 c₁ hP₁ ▸ h_le_hyp_8134
      have h_eq_hyp_4158 := h_step_hyp_6396 c₂ hP₂ ▸ h_step_hyp_62650
      have h_le_hyp_12580 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < matrixMatrixDef_4 (N := C.P) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos h_le_hyp_12580 hg
        linarith
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_sum_lt_of_matrix_lem (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos hpos hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 h_eq_hyp_4070
          · simpa using (div_lt_iff₀ hg).2 h_eq_hyp_4158)
      have h_eq_hyp_8766 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) / matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y) < detSumMatrixDef n
        (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) * matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair y) (a • c₁ + b • c₂) *
          matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)))
      rw [h_step_hyp_6396 _ h_eq_hyp_8766, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ h, IsMvpolyPolyPropPred52 C.toPair H φ y h →
      ∀ᶠ p in 𝓝 (y, h), p.1 ∈ S → IsMvpolyPolyPropPred52 C.toPair H φ p.1 p.2 := by
    rintro y hyS h ⟨⟨m, hm, h_finrank_eq_hyp_24⟩, hΦ, hΓ⟩
    have hy := hyS.1
    have mvpoly_poly_supp_mem_lem_114 : Continuous fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => mvpolyPolyDef_732 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.field i l)).comp continuous_fst
    have hwc : Continuous fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => mvpolyPolyDef_1158 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst
    have huc : Continuous fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => mvpolyPolyMatrixDef_58 C.toPair p.1 :=
      continuous_pi fun l => (MvPolynomial.continuous_eval (C.euler l)).comp continuous_fst
    have hF : Continuous fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair p.1) p.2 :=
      (matrix_eq_of_cont_lem_8 (N := N) (R := C.R)).comp (mvpoly_poly_supp_mem_lem_114.prodMk continuous_snd)
    have h_step_hyp_10708 : Continuous fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair p.1) p.2 :=
      Continuous.comp (g := fun q : (Fin C.R → Space2 C.P) × Matrix (Fin C.R) (Fin C.R) ℂ => matrixSumMatrixDef_8 q.1 q.2)
        (f := fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => (mvpolyPolyDef_1158 C.toPair p.1, p.2))
        matrix_eq_of_cont_lem_8 (hwc.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}, p.1 ∈ C.matrix_linear_nonempty_lem_12 := fun p hp => hp.1
    have h_step_hyp_10776 : ContinuousWithinAt (fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, h) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, h)) (h_ne_zero_hyp_124 y hy) continuous_fst.continuousWithinAt hT
    have h_step_hyp_52700 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have h_cont_hyp_218 : ContinuousWithinAt (fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (Matrix.of (H p.1) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair p.1) p.2).trace.re) {p | p.1 ∈ S} (y, h) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, h))
        (f := fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair p.1) p.2))
        h_step_hyp_52700.continuousAt (h_step_hyp_10776.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        Real.exp (-φ p.1) / matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair p.1)) {p | p.1 ∈ S} (y, h) := by
      have : ContinuousWithinAt φ C.matrix_linear_nonempty_lem_12 y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact ((this.comp continuous_fst.continuousWithinAt hT).neg.rexp).div
        (cont_eq_lem_56.comp huc).continuousWithinAt (h_eq_hyp_2426 y hyS).ne'
    have hN : ContinuousAt (fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair p.1))
        (y, h) :=
      ContinuousAt.comp (g := sqrtNormDef) (f := fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => mvpolyPolyMatrixDef_58 C.toPair p.1)
        (x := (y, h)) (cont_eq_lem_148 (hu0 y hyS)) huc.continuousAt
    have hq : Continuous fun q : Space2 C.P × Matrix (Fin C.P) (Fin C.P) ℂ =>
        detSumMatrixDef n (matrixDef_116 q.1 * q.2 * matrixDef_116 q.1) :=
      cont_matrix_det_eq_lem_2.comp (((cont_eq_lem_228.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
        (cont_eq_lem_228.comp continuous_fst))
    have h_cont_hyp_36 : ContinuousAt (fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ => detSumMatrixDef n
        (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair p.1)) * matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair p.1) p.2 *
          matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair p.1)))) (y, h) :=
      hq.continuousAt.comp (f := fun p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair p.1), matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair p.1) p.2)) (hN.prodMk h_step_hyp_10708.continuousAt)
    have h1 : ∀ᶠ p in 𝓝[{p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        (Matrix.of (H p.1) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair p.1) p.2).trace.re < n :=
      h_cont_hyp_218.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : Space2 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        Real.exp (-φ p.1) / matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair p.1) < detSumMatrixDef n
          (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair p.1)) * matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair p.1) p.2 *
            matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair p.1))) :=
      hφw.eventually_lt h_cont_hyp_36.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, h)).eventually (matrix_linear_le_of_matrix_lem_46 hm h_finrank_eq_hyp_24)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have coeff_ne_zero_of_val_lem : ∀ y ∈ S, ∃ h, h.IsHermitian ∧ IsMvpolyPolyPropPred52 C.toPair H φ y h := by
    intro y hyS
    have hy := hyS.1
    have hy1 := hyS.2
    obtain ⟨c, hc, h_step_hyp_63048, h_step_hyp_40024⟩ := hsup.2 y hy
    set S' : Matrix (Fin n) (Fin C.R) ℂ := Matrix.of c with hS'
    have hξ : ∀ ξ : Space2 C.P, matrixNormSumDef (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyPolyDef_1158 C.toPair y i) =
        convexMeasureDef_116 (S'ᴴ * S') fun i => ξ ⬝ᵥ mvpolyPolyDef_1158 C.toPair y i := by
      intro ξ
      rw [matrix_linear_eq_of_matrix_lem_1074]
      congr 1
      funext j
      rw [dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have h_matrix_eq_hyp_24 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    rw [sumDef_264 y hy (S'ᴴ * S') c hyS h_matrix_eq_hyp_24 fun ξ _ => hξ ξ] at h_step_hyp_63048
    rw [hy1, one_pow, mul_one, hΓ y hyS (S'ᴴ * S') c h_matrix_eq_hyp_24 fun ξ _ => hξ ξ] at h_step_hyp_40024
    have h_exp_hyp_72 : Real.exp (-φ y) / matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y) < detSumMatrixDef n
        (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) * matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair y) (S'ᴴ * S') *
          matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y))) := by
      rw [div_lt_iff₀ (h_eq_hyp_2426 y hyS)]
      linarith
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin C.R) (Fin C.R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h_eventually_hyp_172 : ∀ᶠ t in 𝓝 (0 : ℝ),
        (Matrix.of (H y) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (matrix_eq_of_cont_lem_8.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using h_step_hyp_63048)
    have h_eventually_hyp_158 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) / matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair y) < detSumMatrixDef n
        (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) * matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair y) (S'ᴴ * S' + t • 1) *
          matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y))) := by
      have : Continuous fun t : ℝ => detSumMatrixDef n (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y)) *
          matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair y) (S'ᴴ * S' + t • 1) * matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y))) :=
        cont_matrix_det_eq_lem_2.comp ((continuous_const.matrix_mul
          (matrix_eq_of_cont_lem_8.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using h_exp_hyp_72)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (h_eventually_hyp_172.and h_eventually_hyp_158)
    obtain ⟨t, ⟨h_step_hyp_52032, h_step_hyp_48110⟩, ht⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, h_matrix_eq_hyp_24.add (convex_measure_prop_of_matrix_lem_12 Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩,
      h_step_hyp_52032, h_step_hyp_48110⟩
    have := matrix_linear_eq_of_matrix_lem_1074 S' x
    unfold convexMeasureDef_116 at this
    have hx : 0 ≤ matrixNormSumDef (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = matrixNormSumDef x := by
      simp only [matrixNormSumDef, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have h_mem_hyp_634 : ∀ y ∈ S, ∀ h, IsMvpolyPolyPropPred52 C.toPair H φ y h → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      IsMvpolyPolyPropPred52 C.toPair H φ (a • y) h := by
    rintro y ⟨hy, hy1⟩ h ⟨h_finrank_eq_hyp_24, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨artin_galois_eq_lem_6832, h_step_hyp_42908, hde⟩ := C.degrees
    have hsa : mvpolyPolyDef_732 C.toPair (a • y) = fun i => a ^ C.e • mvpolyPolyDef_732 C.toPair y i := by
      funext i l
      simp [mvpolyPolyDef_732, mvpoly_poly_eq_lem_864 (artin_galois_eq_lem_6832 i l) a y, smul_eq_mul]
    have hwa : mvpolyPolyDef_1158 C.toPair (a • y) = fun i => a ^ (C.e + C.k) • mvpolyPolyDef_1158 C.toPair y i := by
      funext i l
      simp [mvpolyPolyDef_1158, mvpoly_poly_eq_lem_864 (h_step_hyp_42908 i l) a y, smul_eq_mul]
    have hua : mvpolyPolyMatrixDef_58 C.toPair (a • y) = a ^ (C.k + 1) • mvpolyPolyMatrixDef_58 C.toPair y := by
      funext l
      simp [mvpolyPolyMatrixDef_58, mvpoly_poly_eq_lem_864 (hde l) a y, smul_eq_mul]
    have hae : ∀ m : ℕ, ‖a ^ m‖ = 1 := fun m => by rw [norm_pow, ha, one_pow]
    have h_analytic_hyp_18 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine matrix_linear_eq_of_matrix_lem_1432 (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((polynomial_rings_eq_lem_496 y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, norm_eq_of_matrix_lem_16, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨h_finrank_eq_hyp_24, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * matrixSumMatrixDef_8 (mvpolyPolyDef_732 C.toPair (a • y)) h).trace.re < n
      rw [h_analytic_hyp_18, hsa, matrix_linear_eq_of_matrix_norm_lem _ _ (hae _)]
      exact hΦ
    · show Real.exp (-φ (a • y)) / matrixNormSumDef (mvpolyPolyMatrixDef_58 C.toPair (a • y)) < detSumMatrixDef n
        (matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair (a • y))) * matrixSumMatrixDef_8 (mvpolyPolyDef_1158 C.toPair (a • y)) h *
          matrixDef_116 (sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair (a • y))))
      rw [hφa, hua, matrix_linear_eq_of_norm_lem_14 _ (hae _), matrix_linear_eq_of_norm_lem_18 _ (hae _), norm_le_lem_182, hae, one_pow, one_mul, hwa,
        matrix_linear_eq_of_matrix_norm_lem _ _ (hae _)]
      exact hΓ
  obtain ⟨hc, h_mem_hyp_1054⟩ := mvpoly_poly_mem_of_compact_convex_lem h_step_hyp_22892 (fun y hy => hy.2) _ hconv hopen coeff_ne_zero_of_val_lem h_mem_hyp_634
  refine ⟨hc, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨h_matrix_eq_hyp_24, ⟨m, hm, h_finrank_eq_hyp_24⟩, hΦ, h_step_hyp_28788⟩ := h_mem_hyp_1054 y hyS
  refine ⟨matrix_linear_prop_of_matrix_lem_212 h_matrix_eq_hyp_24 hm h_finrank_eq_hyp_24, fun c _ hξ => ⟨?_, ?_⟩⟩
  · have h_step_hyp_30254 : ∀ ξ : Space2 C.P, ξ ⬝ᵥ sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y) = 0 →
        matrixNormSumDef (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyPolyDef_1158 C.toPair y i) =
          convexMeasureDef_116 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ mvpolyPolyDef_1158 C.toPair y i := fun ξ h_ne_zero_hyp_416 => by
      have := hξ ξ (h_step_hyp_2670 y hyS ξ h_ne_zero_hyp_416)
      simp only [h_exp_le_hyp_16] at this
      exact this
    rw [sumDef_264 y hy _ c hyS h_matrix_eq_hyp_24 h_step_hyp_30254]
    exact hΦ.le
  · have h_step_hyp_30254 : ∀ ξ : Space2 C.P, ξ ⬝ᵥ sqrtNormDef (mvpolyPolyMatrixDef_58 C.toPair y) = 0 →
        matrixNormSumDef (fun j => ξ ⬝ᵥ ∑ i, c j i • mvpolyPolyDef_1158 C.toPair y i) =
          convexMeasureDef_116 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ mvpolyPolyDef_1158 C.toPair y i := fun ξ h_ne_zero_hyp_416 => by
      have := hξ ξ (h_step_hyp_2670 y hyS ξ h_ne_zero_hyp_416)
      simp only [h_exp_le_hyp_16] at this
      exact this
    rw [hΓ y hyS _ c h_matrix_eq_hyp_24 h_step_hyp_30254]
    rw [div_lt_iff₀ (h_eq_hyp_2426 y hyS)] at h_step_hyp_28788
    linarith

end Arithmetic2.Hyperbolic.Log2
