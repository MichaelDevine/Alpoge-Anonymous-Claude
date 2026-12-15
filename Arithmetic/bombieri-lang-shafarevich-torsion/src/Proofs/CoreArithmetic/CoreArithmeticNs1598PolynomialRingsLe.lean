import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

namespace Arithmetic2.Hyperbolic.CoreArithmeticNs1598

open Arithmetic2.Hyperbolic

variable {N : ℕ}

theorem polynomial_rings_le_lem_1180 (v : Space2 N) : 0 ≤ matrixNormSumDef v := by
  unfold matrixNormSumDef; positivity

theorem norm_le_lem_182 (c : ℂ) (y : Space2 N) : matrixNormSumDef (c • y) = ‖c‖ ^ 2 * matrixNormSumDef y := by
  unfold matrixNormSumDef; rw [Finset.mul_sum]; congr 1; ext i; simp [mul_pow]

theorem core_arithmetic_le_lem_1090 (a b : Space2 N) : matrixNormSumDef (a - b) ≤ 2 * matrixNormSumDef a + 2 * matrixNormSumDef b := by
  unfold matrixNormSumDef; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a i) (b i)) 2
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

theorem norm_le_lem_386 (a b : Space2 N) : ‖star a ⬝ᵥ b‖ ≤ matrixNormSumDef a + matrixNormSumDef b := by
  unfold matrixNormSumDef dotProduct
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), norm_nonneg (a i), norm_nonneg (b i)]

theorem norm_sum_le_lem_44 {M : ℝ} {v : Space2 N} (h : ‖v‖ ≤ M) : matrixNormSumDef v ≤ N * M ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans h) 2
    _ = N * M ^ 2 := by simp

theorem norm_eq_lem_260 (a b : Space2 N) (c : ℂ) :
    matrixNormSumDef (a - c • b) = matrixNormSumDef a + ‖c‖ ^ 2 * matrixNormSumDef b - 2 * (c * star (star b ⬝ᵥ a)).re := by
  unfold matrixNormSumDef dotProduct
  rw [star_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, star_mul']
  ring

theorem sqrt_norm_le_lem_6 (v : Space2 N) : ‖v‖ ^ 2 ≤ matrixNormSumDef v := by
  have h0 : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef v) ^ 2 := by gcongr
    _ = matrixNormSumDef v := Real.sq_sqrt h0

theorem cont_eq_lem_56 : Continuous (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem norm_ne_zero_lem_18 {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : matrixNormSumDef v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp core_arithmetic_eq_lem_15176
  have h1 : 0 < ‖v i‖ ^ 2 := by positivity
  have h2 : ‖v i‖ ^ 2 ≤ matrixNormSumDef v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  linarith

end Arithmetic2.Hyperbolic.CoreArithmeticNs1598
