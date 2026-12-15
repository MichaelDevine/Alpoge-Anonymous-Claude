module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844TendstoExistsPred10

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

namespace CombinatoricsGraphNs886

private lemma combinatorics_graph_le_lem_2464 {J i y : ℕ} (matrix_eq_zero_lem_168 : 0 < J) (hi : 1 ≤ i) (h : (i - 1) / J = y) :
    y * J < i ∧ i ≤ y * J + J := by
  subst h
  have h1 := Nat.div_mul_le_self (i - 1) J
  have h2 := Nat.lt_div_mul_add (a := i - 1) matrix_eq_zero_lem_168
  omega

private lemma card_le_lem_988 {J t : ℕ} (matrix_eq_zero_lem_168 : 0 < J) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t) :
    S.card < (S.filter (fun i => i ≤ t / J * J)).card + J := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ≤ t / J * J)
  have hsub : S.filter (fun i => ¬ i ≤ t / J * J) ⊆ Finset.Ioc (t / J * J) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (hS i hi.1).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have h2 := Nat.lt_div_mul_add (a := t) matrix_eq_zero_lem_168
  omega

end CombinatoricsGraphNs886

open CombinatoricsGraphNs886 in
theorem combinatorics_graph_lt_lem_120 : CombinatoricsGraphNs886 := by
  intro J t S matrix_eq_zero_lem_168 hJt hS hcard
  have h_lt_hyp_1466 : 0 < J := matrix_eq_zero_lem_168
  set B := t / J with h_step_hyp_21066
  have hJB : J ≤ B := by
    rw [h_step_hyp_21066, Nat.le_div_iff_mul_le h_lt_hyp_1466]
    nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le h_lt_hyp_1466 hJB
  have h_le_hyp_8136 : B * J ≤ t := Nat.div_mul_le_self t J
  set S' := S.filter (fun i => i ≤ B * J) with h_step_hyp_11308
  have hlt : S.card < S'.card + J := card_le_lem_988 h_lt_hyp_1466 S hS
  have hmaps : ∀ i ∈ S', (i - 1) / J ∈ Finset.range B := by
    intro i hi
    rw [h_step_hyp_11308, Finset.mem_filter] at hi
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul h_lt_hyp_1466]
    have := (hS i hi.1).1
    omega
  have coeff_ne_zero_of_val_lem : (Finset.range B).Nonempty := Finset.nonempty_range_iff.mpr hB0.ne'
  have hmul : (Finset.range B).card • ((S'.card : ℝ) / B) ≤ (S'.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    have h_subset_hyp_210 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [mul_div_cancel₀ _ h_subset_hyp_210.ne']
  obtain ⟨y, hy, h_step_hyp_37882⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps coeff_ne_zero_of_val_lem hmul
  rw [Finset.mem_range] at hy
  refine ⟨y * J, ?_, ?_⟩
  · have : (y + 1) * J ≤ B * J := Nat.mul_le_mul_right J hy
    nlinarith
  · have hsub : S'.filter (fun i => (i - 1) / J = y) ⊆
        S.filter (fun i => y * J < i ∧ i ≤ y * J + J) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hiS : i ∈ S := (Finset.mem_filter.mp hi.1).1
      exact ⟨hiS, combinatorics_graph_le_lem_2464 h_lt_hyp_1466 (hS i hiS).1 hi.2⟩
    have hle : ((S'.filter (fun i => (i - 1) / J = y)).card : ℝ) ≤
        ((S.filter (fun i => y * J < i ∧ i ≤ y * J + J)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ (le_trans h_step_hyp_37882 hle)
    have h_subset_hyp_210 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [le_div_iff₀ h_subset_hyp_210]
    have h_le_hyp_14064 : (J : ℝ) ≤ B := by exact_mod_cast hJB
    have h_le_hyp_12258 : (B : ℝ) * J ≤ t := by exact_mod_cast h_le_hyp_8136
    have h_card_lt_hyp_12 : (S.card : ℝ) < S'.card + J := by exact_mod_cast hlt
    have matrix_linear_eq_lem_5150 : ((J : ℝ) / 7 - 1) * B = (B * J) / 7 - B := by ring
    rw [matrix_linear_eq_lem_5150]
    linarith

end Arithmetic2.CoreArithmeticNs1844
