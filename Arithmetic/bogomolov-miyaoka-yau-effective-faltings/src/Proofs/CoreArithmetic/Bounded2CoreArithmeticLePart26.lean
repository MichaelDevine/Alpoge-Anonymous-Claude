import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n}

theorem CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6738 (hN : K.CoreArithmeticNs1444) (I : K.C) : 0 ≤ K.IsTensorLiouvilleLtPred I ∧ K.IsTensorLiouvilleLtPred I ≤ K.x := by
  unfold CoreArithmeticNs104.IsTensorLiouvilleLtPred
  split_ifs
  exacts [⟨le_rfl, hN.IsSchemesCurvesNeZeroPred10.2.2.2.2.2⟩, ⟨hN.IsSchemesCurvesNeZeroPred10.2.2.2.2.2, le_rfl⟩]

theorem CoreArithmeticNs104.CoreArithmeticNs1444.exp_abs_eq_zero_lem (hN : K.CoreArithmeticNs1444) (t : ℝ) (I : K.C) : K.exp_eventually_lem_18 t I ≤ K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I := by
  unfold CoreArithmeticNs104.exp_eventually_lem_18
  split_ifs
  · exact le_rfl
  · linarith [(hN.core_arithmetic_le_lem_6738 I).2, hN.flat.2, hN.core_arithmetic_le_lem_4924, div_pos hN.core_arithmetic_le_lem_4924 (hN.core_arithmetic_le_lem_4584 12)]

theorem CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_zero_of_exp_abs_lem (hN : K.CoreArithmeticNs1444) {t c : ℝ} {I : K.C} {z : ℤ} (ht : t < 3 * K.x) (hc : c ≤ 100)
    (hz : |(z : ℝ)| ≤ c * (Real.exp t * Real.exp (K.exp_eventually_lem_18 t I))) : z = 0 := by
  have matrix_eq_zero_lem_168 : 100 ≤ K.J := by
    have h := hN.core_arithmetic_le_lem_16 hN.core_arithmetic_le_lem_4924.le (show 0 < 60 by norm_num)
    rw [pow_zero, div_one] at h
    linarith [hN.IsSchemesCurvesNeZeroPred10.1, hN.IsSchemesCurvesNeZeroPred10.2.1, hN.IsSchemesCurvesNeZeroPred10.2.2.1]
  have h₁ : Real.exp t * Real.exp (K.exp_eventually_lem_18 t I) ≤ Real.exp (-K.J) := by
    rw [← Real.exp_add, CoreArithmeticNs104.exp_eventually_lem_18, if_neg ht.not_ge]
    exact Real.exp_le_exp.2 (by linarith [hN.flat.2])
  have h₂ : 100 * Real.exp (-K.J) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K.J]
  have h₃ := (hz.trans (mul_le_mul hc h₁ (by positivity) (by norm_num))).trans_lt h₂
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)

theorem log_lt_of_prime_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} (hN : K.CoreArithmeticNs1444)
    (hR : CombinatoricsGraphNs294 K dep τ) {R : CoreArithmeticLawsNs K dep τ} {q : Nat.Primes} {m : ℕ} (hg : CoreArithmeticNs3170 R q m) {l : ι}
    (h : top K τ l ≠ core_arithmetic_le_lem_14 K τ l) : (m * core_arithmetic_le_lem_14 K τ l : ℕ) * Real.log (q : ℕ) < 3 * K.x := by
  refine lt_of_le_of_lt ?_ (not_le.1 fun h' => h ((hR.top_mem l).2.2.2 h'))
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.hi.trans (by linarith [hN.IsSchemesCurvesNeZeroPred10.1])) (Nat.cast_nonneg _)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
