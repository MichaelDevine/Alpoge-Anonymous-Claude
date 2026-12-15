module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExistsPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CoreArithmeticNs3582

theorem abs_le_lem_2000 {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact hb1.trans (le_max_right _ _)

theorem core_arithmetic_le_lem_764 {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 1 / ((t : ℝ) + 1) ≤ ε ∧ 1 / ((t : ℝ) + 1) ≤ 1 := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨t, ht.le, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

theorem exp_le_lem_430 (m : ℕ) : (1 : ℝ) ≤ (AbcStatement.naturalRadical m : ℝ) := by
  have h : 0 < AbcStatement.naturalRadical m := by
    unfold AbcStatement.naturalRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem log_coeff_nat_deg_le_lem (f : ℤ[X]) (i : ℕ) :
    Real.log (max 1 |(f.coeff i : ℝ)|) ≤
      ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|) := by
  have hnn : ∀ j ∈ Finset.range (f.natDegree + 1), 0 ≤ Real.log (max 1 |(f.coeff j : ℝ)|) :=
    fun j _ => Real.log_nonneg (le_max_left _ _)
  by_cases hi : i ≤ f.natDegree
  · exact Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    simpa using Finset.sum_nonneg hnn

end CoreArithmeticNs3582

open CoreArithmeticNs3582 in
theorem nat_deg_ne_zero_lem_12 : ∀ (h_step_hyp_23996 : CoreArithmeticNs3180), CoreArithmeticNs3582 := by
  intro hR hI f hsep ε hε
  by_cases hn : f.natDegree < 2
  · refine ⟨1, one_pos, fun a b _ coeff_ne_zero_of_val_lem => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
    have hn1 : (f.natDegree : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (abs_le_lem_2000 hb) (by linarith)).trans (exp_le_lem_430 _)
  · have hn2 : 2 ≤ f.natDegree := not_lt.mp hn
    obtain ⟨t, h_eq_hyp_2690, core_arithmetic_eq_lem_1284⟩ := core_arithmetic_le_lem_764 hε
    obtain ⟨A, hA, h_step_hyp_45128⟩ := hI f.natDegree t hn2
    set δ : ℝ := 1 / ((t : ℝ) + 1)
    set B : ℝ := ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|)
    refine ⟨Real.exp (-(((f.natDegree : ℝ) - 1 - δ) * A * (1 + B))), Real.exp_pos _, fun a b hab coeff_ne_zero_of_val_lem => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
    have key := hR f.natDegree δ A hn2 core_arithmetic_eq_lem_1284 hA h_step_hyp_45128 f rfl hsep B (log_coeff_nat_deg_le_lem f) a b hab coeff_ne_zero_of_val_lem
    refine le_trans ?_ key
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (abs_le_lem_2000 hb) (by linarith)) (Real.exp_pos _).le

end Arithmetic2.LinearRecurrenceNs154
