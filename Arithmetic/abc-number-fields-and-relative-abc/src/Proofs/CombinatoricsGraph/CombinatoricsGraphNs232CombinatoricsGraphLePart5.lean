import Proofs.CoreArithmetic.ECoreArithmeticLePart4
import Proofs.CoreArithmetic.CoreArithmeticNs3364PrimeProdLe

open scoped BigOperators
noncomputable section

namespace Arithmetic2.E.CombinatoricsGraphNs232
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

theorem combinatorics_graph_le_of_prime_lem_24 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeDef_198 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem prime_card_abs_eq_lem (J : ℝ) : (primeDef_198 J).card = IsDisjointAbsPrimeEventuallyPred J := by
  unfold primeDef_198
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
      Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [IsDisjointAbsPrimeEventuallyPred, Finset.filter_filter, and_self])
    | (simp [IsDisjointAbsPrimeEventuallyPred, Finset.filter_filter])
    | (congr 1; ext; simp)

end Arithmetic2.E.CombinatoricsGraphNs232

namespace Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812
open Arithmetic2.E PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

theorem combinatorics_graph_le_lem_584 : IsCoreArithmeticLePred274 := by
  intro J matrix_eq_zero_lem_168
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) matrix_eq_zero_lem_168
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3364.IsPrimeProdLePred m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast polynomial_rings_eq_lem_774)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast norm_le_lem_540
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have h_le_hyp_1552 : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3364.card_le_lem_146 matrix_eq_zero_lem_168 h_le_hyp_1552).trans
      (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem combinatorics_graph_le_lem_2016 : IsCoreArithmeticEqPred546 := by
  intro hW J matrix_eq_zero_lem_168 B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have h_lt_hyp_822 : (0 : ℝ) < J ^ 10 := pow_pos h_lt_hyp_1466 10
  refine ⟨?_, ?_⟩
  · have hn : (primeDef_198 J).card ≤ ((primeDef_198 J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((primeDef_198 J).card : ℝ) ≤ (((primeDef_198 J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [prime_card_abs_eq_lem] at hr
    have h_eq_hyp_32 := hW J matrix_eq_zero_lem_168
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos h_lt_hyp_1466 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, val_fld_2436⟩ := combinatorics_graph_le_of_prime_lem_24 h_lt_hyp_1466.le hP
    refine ⟨hA, val_fld_2436, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le h_lt_hyp_822 hA
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 val_fld_2436
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) h_lt_hyp_822.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end Arithmetic2.E.CombinatoricsGraphNs232.CombinatoricsGraphNs812
