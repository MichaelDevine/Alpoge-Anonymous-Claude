module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3364

theorem card_le_of_sum_lem {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) {a M : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (h : ∑ i ∈ s, u i ≤ a * M) :
    ((s.filter fun i => a < u i).card : ℝ) ≤ M := by
  rcases (s.filter fun i => a < u i).eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
  · simpa [he] using hM
  have hlt := sum_lt_sum_of_nonempty coeff_ne_zero_of_val_lem fun i hi => (mem_filter.1 hi).2
  have hsub : ∑ i ∈ s.filter (fun i => a < u i), u i ≤ ∑ i ∈ s, u i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hu i hi
  rw [sum_const, nsmul_eq_mul, mul_comm] at hlt
  exact (lt_of_mul_lt_mul_left (hlt.trans_le (hsub.trans h)) ha).le

theorem card_le_lem_72 {Θ : Type*} [Fintype Θ] [Nonempty Θ] (u : Θ → ℝ) (hu : ∀ θ, 0 ≤ u θ)
    {A : ℝ} (hA : (𝔼 θ, u θ) ≤ A) :
    ((univ.filter fun θ => 3 * A < u θ).card : ℝ) ≤ Fintype.card Θ / 3 := by
  have hn : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ A := (expect_nonneg fun θ _ => hu θ).trans hA
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn] at hA
  refine card_le_of_sum_lem univ u (fun θ _ => hu θ) (by positivity) (by positivity) ?_
  linarith

theorem core_arithmetic_exists_lem_1222 {Θ : Type*} [Fintype Θ] [Nonempty Θ] (u v : Θ → ℝ)
    (hu : ∀ θ, 0 ≤ u θ) (core_arithmetic_eq_lem_15176 : ∀ θ, 0 ≤ v θ) {A B : ℝ} (hA : (𝔼 θ, u θ) ≤ A) (hB : (𝔼 θ, v θ) ≤ B) :
    ∃ θ, u θ ≤ 3 * A ∧ v θ ≤ 3 * B := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hsub : (univ : Finset Θ) ⊆
      (univ.filter fun θ => 3 * A < u θ) ∪ univ.filter fun θ => 3 * B < v θ := by
    intro θ _
    by_cases h : u θ ≤ 3 * A
    · simp [coeff_ne_zero_of_val_lem θ h]
    · simp [not_le.1 h]
  have hc : ((univ : Finset Θ).card : ℝ) ≤
      (univ.filter fun θ => 3 * A < u θ).card + (univ.filter fun θ => 3 * B < v θ).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hn : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  rw [card_univ] at hc
  linarith [card_le_lem_72 u hu hA, card_le_lem_72 v core_arithmetic_eq_lem_15176 hB]

theorem log_card_le_lem_60 {m : ℕ} (hm : m ≠ 0) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log m := by
  have deriv_coeff_nat_deg_le_lem_6 : 2 ^ m.primeFactors.card ≤ m :=
    (pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
  have h_exists_hyp_204 : (2 : ℝ) ^ m.primeFactors.card ≤ m := by exact_mod_cast deriv_coeff_nat_deg_le_lem_6
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) h_exists_hyp_204
  rw [Real.log_pow] at diff_on_diff_exists_lem_8
  have hk : (0 : ℝ) ≤ m.primeFactors.card := by positivity
  nlinarith [Real.log_two_gt_d9]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3364
