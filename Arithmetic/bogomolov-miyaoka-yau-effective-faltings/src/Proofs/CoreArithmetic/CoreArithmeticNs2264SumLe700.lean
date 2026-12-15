import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem sum_le_lem_700 : IsMatrixLinearEqPred1892 := by
  intro n D m polynomial_rings_not_lem_24 polynomialRingsDef_480 sum IsMvpolyPolyCardExistsPred10
  have cut : ∀ k ≤ n, ∑ i ∈ range k, m i + ∑ i ∈ Ico k n, m i = D ∧ k * ∑ i ∈ Ico k n, m i ≤ ∑ i ∈ range n, m i * i :=
    fun k hk => ⟨(sum_range_add_sum_Ico _ hk).trans sum, by
      rw [mul_sum, ← sum_range_add_sum_Ico _ hk]
      exact le_add_left (sum_le_sum fun i hi => mul_comm (m i) i ▸ Nat.mul_le_mul_right _ (mem_Ico.1 hi).1)⟩
  obtain ⟨a1, a2⟩ := cut 1 (by omega)
  rcases lt_or_ge D 10 with h | h
  · exact ⟨(Nat.mul_le_mul_right _ (by omega : n ≤ 2000)).trans (by omega), by omega⟩
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : ∃ k, 2 * k ≤ n ∧ 10 * k ≤ D ∧ n ≤ 400 * k := ⟨max 1 (n / 200), by omega⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := cut k (by omega)
  have polynomial_rings_eq_lem_3516 := sum_le_card_nsmul (range k) _ _ fun i _ => IsMvpolyPolyCardExistsPred10 i
  rw [← mul_sum, card_range, smul_eq_mul] at polynomial_rings_eq_lem_3516
  have polynomial_rings_exists_lem_690 := Nat.mul_le_mul_right D linear_recurrence_eq_lem_486
  have core_arithmetic_le_lem_4402 : 3 * ∑ i ∈ range k, m i ≤ 3 * k + 2 * D := le_of_mul_le_mul_left (a := n) (by linarith) (by omega)
  have val_fld_2500 : n * D ≤ 2000 * ∑ i ∈ range n, m i * i :=
    (Nat.mul_le_mul linear_recurrence_eq_lem_320 (by omega : D ≤ 5 * ∑ i ∈ Ico k n, m i)).trans (by linarith)
  refine ⟨(Nat.mul_le_mul_left n (by omega)).trans val_fld_2500, fun h => ?_⟩
  have := Nat.mul_le_mul_left n h
  omega

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
