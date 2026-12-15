module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1042Part2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphMem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs110
variable {A : MatrixLinearNs110}

structure ConvexMeasureNs8 (A : MatrixLinearNs110) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
    [Fintype θ] where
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
  have hmid := MatrixLinearNs1942.sum_prop_lem_96 c.steps ⟨c.e, c.prop_fld_1986⟩
    (by rw [MatrixLinearNs1942.matrix_linear_eq_lem_10212, MatrixLinearNs1942.matrix_linear_eq_of_matrix_inj_lem c.inj]) N h
  rw [← MatrixLinearNs1942.combinatorics_graph_eq_lem_3078, ← MatrixLinearNs1942.combinatorics_graph_eq_lem_3250] at hmid
  have hs := MatrixLinearNs1942.combinatorics_graph_prop_lem_1274 (MatrixLinearNs1942.combinatorics_graph_iff_lem_214 N hw) hmid q
  rw [MatrixLinearNs1942.combinatorics_graph_eq_lem_4464 N hw, ← (MatrixLinearNs1942.combinatorics_graph_eq_lem_418 N _).matrix_linear_eq_lem_11716, MatrixLinearNs1942.sum_eq_lem_2480,
    MatrixLinearNs1942.matrix_linear_eq_of_matrix_inj_lem c.inj] at hs
  have hg := MatrixLinearNs1942.combinatorics_graph_prop_of_matrix_log_lem c.inj c.word c.bound (N * (q + 1))
    ((((MatrixLinearNs1942.combinatorics_graph_eq_lem_418 N _).symm.card_eq_lem_300 (q + 1)).trans
      (MatrixLinearNs1942.matrix_linear_eq_lem_9310 (q + 1) N _)).combinatorics_graph_prop_lem_670 hs)
  refine hg.mono (le_of_eq ?_)
  push_cast
  ring

private theorem sum_mem_lem_1260 (L : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · simp

private theorem sum_le_lem_708 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_4022 : 0 < L := by rw [hL]; linarith
  have hp : 0 < L ^ k := pow_pos h_le_hyp_4022 k
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hjm => ?_
  have hjk := (Finset.mem_range.1 hjm).le
  have hj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hb := one_add_mul_le_pow (a := -1 / L) (by rw [le_div_iff₀ h_le_hyp_4022]; rw [hL]; linarith) j
  have he : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -1 / L) ^ j := by
    rw [show L ^ k = L ^ j * L ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk],
      show (1 + -1 / L) = (L - 1) / L by field_simp; try ring, div_pow]
    field_simp
    try ring
  have h_lt_hyp_4 : (j : ℝ) * (-1 / L) ≥ -1 / 2 := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ h_le_hyp_4022]; rw [hL]; linarith
  rw [he]
  nlinarith

set_option linter.unusedVariables false in
theorem card_exists_lem_2 (hc : 0 ≤ c.wittSubspaceDef_534) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) :
    A.ConvexMeasureNs1416 (card_eq_lem_300 (L ^ k) c.S) α (α * (L ^ k * ConvexMeasureNs826.matrixLinearDef_900 c.S) +
      c.wittSubspaceDef_534 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  induction k generalizing α with
  | zero =>
    refine (ConvexMeasureNs1416.matrix_log_inj_exists_lem (card_eq_lem_300 (L ^ 0) c.S) α).mono (le_of_eq ?_)
    rw [MatrixLinearNs1942.sum_eq_lem_2480]
    simp
  | succ k ih =>
    have h := c.convex_measure_prop_lem (L - 1) (L ^ k) (ih (α - c.r))
    rw [Nat.sub_add_cancel hL, ← pow_succ] at h
    refine h.mono ?_
    have hH : 0 ≤ ∑ j, Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 (c.U j)) :=
      Finset.sum_nonneg fun j _ => MatrixLinearNs1942.matrix_linear_le_lem_1648 _
    rw [sum_mem_lem_1260]
    push_cast [Nat.cast_sub hL, pow_succ]
    unfold wittSubspaceDef_534
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ k) hH]

theorem convex_measure_le_lem_3544 : c.wittSubspaceDef_534 ≤ 0 := by
  by_contra! hpos
  obtain ⟨B, hB⟩ := convex_measure_exists_lem_542 c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c.wittSubspaceDef_534)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hB.le _ (c.card_exists_lem_2 hpos.le (2 * (k + 1)) (by omega) (k + 1) 0)
  have hs := sum_le_lem_708 (by omega : 0 < k + 1) (L := ((2 * (k + 1) : ℕ) : ℝ)) (by push_cast; ring)
  push_cast at hr hs
  have hp : (0 : ℝ) < (2 * (k + 1)) ^ (k + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le, mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

end ConvexMeasureNs8

end MatrixLinearNs110
end PlacedTensorLiouville
