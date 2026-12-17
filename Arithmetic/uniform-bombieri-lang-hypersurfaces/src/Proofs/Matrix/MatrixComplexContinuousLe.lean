import Proofs.Measure.MeasureIntegralMatrix

noncomputable section

namespace aux_sym_5167.AuxNs5459.MatrixComplexNs7

open aux_sym_5167.AuxNs5459

variable {N : ℕ}

theorem aux_sym_6697 (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v := by
  unfold aux_sym_1914; positivity

theorem aux_eq_lem_2454 (c : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (c • y) = ‖c‖ ^ 2 * aux_sym_1914 y := by
  unfold aux_sym_1914; rw [Finset.mul_sum]; congr 1; ext i; simp [mul_pow]

theorem aux_le_lem_1588 (a b : AuxStruct22 N) : aux_sym_1914 (a - b) ≤ 2 * aux_sym_1914 a + 2 * aux_sym_1914 b := by
  unfold aux_sym_1914; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a i) (b i)) 2
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

theorem norm_le_lem_98 (a b : AuxStruct22 N) : ‖star a ⬝ᵥ b‖ ≤ aux_sym_1914 a + aux_sym_1914 b := by
  unfold aux_sym_1914 dotProduct
  rw [← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), norm_nonneg (a i), norm_nonneg (b i)]

theorem le_of_norm_lem_5 {M : ℝ} {v : AuxStruct22 N} (h : ‖v‖ ≤ M) : aux_sym_1914 v ≤ N * M ^ 2 := by
  unfold aux_sym_1914
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans h) 2
    _ = N * M ^ 2 := by simp

theorem norm_eq_of_complex_lem_26 (a b : AuxStruct22 N) (c : ℂ) :
    aux_sym_1914 (a - c • b) = aux_sym_1914 a + ‖c‖ ^ 2 * aux_sym_1914 b - 2 * (c * star (star b ⬝ᵥ a)).re := by
  unfold aux_sym_1914 dotProduct
  rw [star_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  congr 1; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, star_mul']
  ring

theorem norm_le_lem_191 (v : AuxStruct22 N) : ‖v‖ ^ 2 ≤ aux_sym_1914 v := by
  have h0 : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 v) ^ 2 := by gcongr
    _ = aux_sym_1914 v := Real.sq_sqrt h0

theorem continuous_lem_26 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem aux_ne_zero_lem_310 {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : aux_sym_1914 v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp aux_sym_6589
  have h1 : 0 < ‖v i‖ ^ 2 := by positivity
  have h2 : ‖v i‖ ^ 2 ≤ aux_sym_1914 v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  linarith

end aux_sym_5167.AuxNs5459.MatrixComplexNs7
