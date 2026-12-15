import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixSumEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522PolynomialRingsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522Abs314
import Proofs.ComplexAnalytic.KMatrixLinearNs92

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem convex_measure_le_of_norm_lem_8 (h : MatrixLinearNs1282 Ω) {t : ℝ} (k : ∀ a, ‖CoreArithmeticNs1748 Ω a‖ ≤ t) : 1 ≤ t := by
  have e := TorusFourierNs4.complex_analytic_eq_zero_lem_72 h 0
  have z : TorusFourierNs4.torusFourierDef (0 : Fin g → ℤ) = 0 := funext fun i => by simp [TorusFourierNs4.torusFourierDef]
  simp only [TorusFourierNs4.co, TorusFourierNs4.torus_fourier_eq_zero_lem_2, z, zero_dotProduct, mul_zero, add_zero, neg_zero, TorusFourierNs4.torus_fourier_ne_zero_lem, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := TorusFourierNs4.convexMeasureDef_696 0) (f := fun x => CoreArithmeticNs1748 Ω (0, x))
    (by simp [TorusFourierNs4.convex_measure_eq_lem_7024]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, TorusFourierNs4.convex_measure_eq_lem_7024] using this

theorem norm_le_lem_1064 (h : MatrixLinearNs1282 Ω) : ∃ t : ℝ, ∀ a, ‖CoreArithmeticNs1748 Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := convex_measure_le_lem_4236 h.2
  simp only [← matrix_linear_eq_lem_10374 h.1, exp_card_norm_le_lem_4]
  exact ⟨_, fun a => k.exp_norm_abs_le_lem_20 (abs_sum_le_lem_190 none) a (m := 0) fun l => by
    simpa [matrixMatrixDef_162] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem matrix_linear_prop_of_matrix_lem_118 (h : MatrixLinearNs1282 Ω) : ∃ W, ReflTransGen CoreArithmeticNs24 Ω W ∧ MatrixLinearNs1282 W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    MatrixLinearNs2778 (W.map im) ∧ ∀ c, ∃ a, ‖CoreArithmeticNs1748 W c‖ = ‖CoreArithmeticNs1748 Ω a‖ := by
  obtain ⟨U, hU⟩ := matrix_linear_prop_of_matrix_lem_246 h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := CoreArithmeticNs24.rotate Ω _ u
  have n₁ := norm_exists_of_matrix_det_lem_2 h _ u
  have e : matrixMatrixDef_124 U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [matrixMatrixDef_124, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.absDef_314 h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := CoreArithmeticNs24.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.absDef_314 h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := norm_exists_of_matrix_lem_4 h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem witt_subspace_prop_of_prime_spectrum_ideal_lem (h : MatrixLinearNs1282 Ω) : ∃ W, CombinatoricsGraphNs10 W ∧ ReflTransGen CoreArithmeticNs24 Ω W := by
  obtain ⟨t, ht⟩ := norm_le_lem_1064 h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖CoreArithmeticNs1748 Ω a‖ ^ 4 ≤ 2 ^ k := fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := convex_measure_le_of_norm_lem_8 h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, matrix_linear_eq_lem_4016, n⟩ := matrix_linear_prop_of_matrix_lem_118 h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, matrix_linear_eq_lem_4016⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((CoreArithmeticNs24.invert W i).absDef_314 hW) fun c => by
      obtain ⟨a, ha⟩ := norm_exists_lem_80 hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), matrix_linear_lt_lem_98 hW i]
      have := hk b
      rw [show ‖CoreArithmeticNs1748 (matrixDetAbsDef i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖CoreArithmeticNs1748 Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (CoreArithmeticNs1748 Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (CoreArithmeticNs24.invert W i)).trans s'⟩

end CoreArithmeticNs2522
