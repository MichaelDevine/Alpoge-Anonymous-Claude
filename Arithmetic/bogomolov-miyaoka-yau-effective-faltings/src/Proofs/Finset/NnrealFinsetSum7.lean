import Proofs.Derivation.DerivationMatrixDet29

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_15145 : auxDef_13391 := by
  intro n D m aux_sym_6544 aux_sym_4206 sum aux_sym_2926
  have cut : ∀ k ≤ n, ∑ i ∈ range k, m i + ∑ i ∈ Ico k n, m i = D ∧ k * ∑ i ∈ Ico k n, m i ≤ ∑ i ∈ range n, m i * i :=
    fun k hk => ⟨(sum_range_add_sum_Ico _ hk).trans sum, by
      rw [mul_sum, ← sum_range_add_sum_Ico _ hk]
      exact le_add_left (sum_le_sum fun i hi => mul_comm (m i) i ▸ Nat.mul_le_mul_right _ (mem_Ico.1 hi).1)⟩
  obtain ⟨a1, a2⟩ := cut 1 (by omega)
  rcases lt_or_ge D 10 with h | h
  · exact ⟨(Nat.mul_le_mul_right _ (by omega : n ≤ 2000)).trans (by omega), by omega⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : ∃ k, 2 * k ≤ n ∧ 10 * k ≤ D ∧ n ≤ 400 * k := ⟨max 1 (n / 200), by omega⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := cut k (by omega)
  have aux_sym_5404 := sum_le_card_nsmul (range k) _ _ fun i _ => aux_sym_2926 i
  rw [← mul_sum, card_range, smul_eq_mul] at aux_sym_5404
  have aux_sym_9087 := Nat.mul_le_mul_right D aux_sym_5336
  have aux_sym_7089 : 3 * ∑ i ∈ range k, m i ≤ 3 * k + 2 * D := le_of_mul_le_mul_left (a := n) (by linarith) (by omega)
  have aux_sym_4226 : n * D ≤ 2000 * ∑ i ∈ range n, m i * i :=
    (Nat.mul_le_mul aux_sym_3657 (by omega : D ≤ 5 * ∑ i ∈ Ico k n, m i)).trans (by linarith)
  refine ⟨(Nat.mul_le_mul_left n (by omega)).trans aux_sym_4226, fun h => ?_⟩
  have := Nat.mul_le_mul_left n h
  omega

end aux_sym_5167.AuxNs6291.AuxNs3879
