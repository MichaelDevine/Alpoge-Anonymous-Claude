module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1042
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraph128

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs110
variable {A : MatrixLinearNs110}

structure ConvexMeasureNs8 (A : MatrixLinearNs110) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
  S : A.M.Sub ι
  word : A.ConvexMeasureNs104 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.IsAbsExistsPred4
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  prop_fld_1986 : combinatoricsGraphDef_24 e (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 (core_arithmetic_eq_lem_20108 (IsAbsExistsPred156 g S)) (flat (IsAbsExistsPred156 g S))) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)) = matrix_linear_prop_lem_1388 S T

namespace ConvexMeasureNs8
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : ConvexMeasureNs8 A ι κ₁ κ₂ μ θ)
def wittSubspaceDef_534 : ℝ := A.tau_2 c.g c.S + A.tau_2 (matrixDef_212 κ₁ κ₂) (IsAbsExistsPred156 c.g c.S) - ConvexMeasureNs826.matrixLinearDef_900 c.S * c.r - matrixLogPrimeDef c.g -
  ∑ j, Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (c.U j))
theorem convex_measure_prop_lem (q N : ℕ) {α s : ℝ} (h : A.ConvexMeasureNs1416 (card_eq_lem_300 N c.S) (α - c.r) s) :
    A.ConvexMeasureNs1416 (card_eq_lem_300 (N * (q + 1)) c.S) α
      ((α - c.r) * (N * ConvexMeasureNs826.matrixLinearDef_900 c.S) + q * (s - N * ∑ j, Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (c.U j))) +
        (q + 1) * N * (A.tau_2 c.g c.S + A.tau_2 (matrixDef_212 κ₁ κ₂) (IsAbsExistsPred156 c.g c.S) - matrixLogPrimeDef c.g)) := by
  have hw : A.ConvexMeasureNs104 (IsAbsExistsPred156 c.g c.S) := matrix_eq_lem_2464 _ c.word
  have hl := (MatrixLinearNs1942.matrix_linear_eq_lem_10212 (IsAbsExistsPred156 c.g c.S)).trans (MatrixLinearNs1942.matrix_linear_eq_of_matrix_inj_lem c.inj c.S)
  have hmid := MatrixLinearNs1942.sum_prop_lem_96 c.steps ⟨c.e, c.prop_fld_1986⟩ hl N h
  rw [← MatrixLinearNs1942.combinatorics_graph_eq_lem_3078, ← MatrixLinearNs1942.combinatorics_graph_eq_lem_3250] at hmid
  have h_eq_hyp_1502 := MatrixLinearNs1942.combinatorics_graph_prop_lem_1274 (MatrixLinearNs1942.combinatorics_graph_iff_lem_214 N hw) hmid q
  rw [MatrixLinearNs1942.combinatorics_graph_eq_lem_4464 N hw, ← (MatrixLinearNs1942.combinatorics_graph_eq_lem_418 N _).matrix_linear_eq_lem_11716, MatrixLinearNs1942.sum_eq_lem_2480, MatrixLinearNs1942.matrix_linear_eq_of_matrix_inj_lem c.inj] at h_eq_hyp_1502
  have e := ((MatrixLinearNs1942.combinatorics_graph_eq_lem_418 N (IsAbsExistsPred156 c.g c.S)).symm.card_eq_lem_300 (q + 1)).trans (MatrixLinearNs1942.matrix_linear_eq_lem_9310 _ _ _)
  refine (MatrixLinearNs1942.combinatorics_graph_prop_of_matrix_log_lem c.inj c.word c.bound _ (e.combinatorics_graph_prop_lem_670 h_eq_hyp_1502)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem sum_mem_lem_1260 (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem sum_le_lem_708 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_4022 : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h_le_hyp_4022]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos h_le_hyp_4022 k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem card_exists_lem_2 (hc : 0 ≤ c.wittSubspaceDef_534) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) : A.ConvexMeasureNs1416 (card_eq_lem_300 (L ^ k) c.S) α
    (α * (L ^ k * ConvexMeasureNs826.matrixLinearDef_900 c.S) + c.wittSubspaceDef_534 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (ConvexMeasureNs1416.matrix_log_inj_exists_lem _ α).mono (by rw [MatrixLinearNs1942.sum_eq_lem_2480]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, sum_mem_lem_1260]
    refine (c.convex_measure_prop_lem q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => MatrixLinearNs1942.matrix_linear_le_lem_1648 _)
    unfold wittSubspaceDef_534
    push_cast
    rw [pow_succ]
    linarith

theorem convex_measure_le_lem_3544 : c.wittSubspaceDef_534 ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.wittSubspaceDef_534 := not_le.1 hpos
  obtain ⟨B, hB⟩ := convex_measure_exists_lem_542 c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.wittSubspaceDef_534))
  have core_arithmetic_exists_lem_758 : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have h_sum_hyp_130 : 2 * B < k * c.wittSubspaceDef_534 := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.card_exists_lem_2 hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (sum_le_lem_708 core_arithmetic_exists_lem_758 (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end ConvexMeasureNs8

end MatrixLinearNs110
end PlacedTensorLiouville
