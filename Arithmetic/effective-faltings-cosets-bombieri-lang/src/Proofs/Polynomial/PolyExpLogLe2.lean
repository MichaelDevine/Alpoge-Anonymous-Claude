module
public import Proofs.Polynomial.PolyPrimeCoeff

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs6133

theorem aux_le_lem_8587 {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact hb1.trans (le_max_right _ _)

theorem aux_le_lem_1055 {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 1 / ((t : ℝ) + 1) ≤ ε ∧ 1 / ((t : ℝ) + 1) ≤ 1 := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨t, ht.le, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

theorem aux_le_lem_6782 (m : ℕ) : (1 : ℝ) ≤ (aux_sym_4157.aux_sym_9553 m : ℝ) := by
  have h : 0 < aux_sym_4157.aux_sym_9553 m := by
    unfold aux_sym_4157.aux_sym_9553
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem poly_log_le_lem_2 (f : ℤ[X]) (i : ℕ) :
    Real.log (max 1 |(f.coeff i : ℝ)|) ≤
      ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|) := by
  have hnn : ∀ j ∈ Finset.range (f.natDegree + 1), 0 ≤ Real.log (max 1 |(f.coeff j : ℝ)|) :=
    fun j _ => Real.log_nonneg (le_max_left _ _)
  by_cases hi : i ≤ f.natDegree
  · exact Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    simpa using Finset.sum_nonneg hnn

end AuxNs6133

open AuxNs6133 in
theorem aux_lem_4943 : ∀ (h_step_21272 : AuxNs5443), AuxNs6133 := by
  intro hR hI f hsep ε hε
  by_cases hn : f.natDegree < 2
  · refine ⟨1, one_pos, fun a b _ aux_sym_8036 => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul aux_sym_8036
    have hn1 : (f.natDegree : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (aux_le_lem_8587 hb) (by linarith)).trans (aux_le_lem_6782 _)
  · have hn2 : 2 ≤ f.natDegree := not_lt.mp hn
    obtain ⟨t, h_step_15519, aux_sym_799⟩ := aux_le_lem_1055 hε
    obtain ⟨A, hA, h_step_39849⟩ := hI f.natDegree t hn2
    set δ : ℝ := 1 / ((t : ℝ) + 1)
    set B : ℝ := ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|)
    refine ⟨Real.exp (-(((f.natDegree : ℝ) - 1 - δ) * A * (1 + B))), Real.exp_pos _, fun a b hab aux_sym_8036 => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul aux_sym_8036
    have key := hR f.natDegree δ A hn2 aux_sym_799 hA h_step_39849 f rfl hsep B (poly_log_le_lem_2 f) a b hab aux_sym_8036
    refine le_trans ?_ key
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (aux_le_lem_8587 hb) (by linarith)) (Real.exp_pos _).le

end aux_sym_5167.AuxNs6011
