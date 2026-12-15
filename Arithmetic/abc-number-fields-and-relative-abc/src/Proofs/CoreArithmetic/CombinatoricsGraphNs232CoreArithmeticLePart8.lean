import Proofs.CoreArithmetic.CoreArithmeticNs3278CombinatoricsGraphNs232Part3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

private theorem core_arithmetic_le_of_prime_lem_66 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeDef_198 J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime :=
      Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem core_arithmetic_le_lem_4366 : IsSumZmodLePred2 := by
  intro A d n W P hP
  have matrix_eq_zero_lem_168 : (0 : ℝ) ≤ W.J := by linarith [W.val_fld_6034.combinatorics_graph_le_lem_480]
  obtain ⟨h, h'⟩ := core_arithmetic_le_of_prime_lem_66 matrix_eq_zero_lem_168 hP
  obtain ⟨𝒥, h_measurable_hyp_16, -⟩ := W.val_fld_4452.IsAbsExistsPred204
  have eq := (h_measurable_hyp_16 P h h').2
  have B := W.coreArithmeticDef_1396 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact sum_mem_lem_720 (𝒥 P h h') (IsConvexMeasureLePred94 W.b W.t) (log_le_lem_1144 W.val_fld_4452.abs_le_lem_2164) fun x hx =>
      ⟨(W.val_fld_4452.mem x hx).1, (W.val_fld_4452.mem x hx).2.trans (by exact_mod_cast convex_measure_le_lem_3932)⟩
  · refine (B.sum_ne_zero_of_abs_lem E a hE).trans (le_of_eq ?_)
    simp only [CombinatoricsGraphNs232.coreArithmeticDef_2188]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232
