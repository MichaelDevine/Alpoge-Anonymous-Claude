module
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphEqPart3

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem card_le_lem_286 {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, ConvexMeasureNs826.matrixLinearDef_900 (A j) ≤ c) : ConvexMeasureNs826.matrixLinearDef_900 (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [ConvexMeasureNs826.core_arithmetic_le_lem_4348 (A j) (s.sup A), h j]

namespace CoreArithmeticNs3906
variable (S : CoreArithmeticNs3906 M) (N : ℕ)

def computable_eq_lem_18 : M.Sub Unit := ⨆ i, ((S.toCoreArithmeticNs506.suppSumProdDef N).matrixLinearDef_58 (S.u 1)).matrixLinearDef_58 (S.π i)

theorem combinatorics_graph_mem_lem_110 : S.computable_eq_lem_18 N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, IsSubmoduleAbsExistsPred2 (S.U m * S.π l) := by
  rw [computable_eq_lem_18, S.toCoreArithmeticNs506.core_arithmetic_eq_lem_7352, S.combinatorics_graph_prop_lem_512.combinatorics_graph_mem_lem_184]

theorem combinatorics_graph_mem_lem_90 : S.computable_eq_lem_18 N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, IsSubmoduleAbsExistsPred2 (S.V m * S.π l) := by
  rw [computable_eq_lem_18, S.join, S.toCoreArithmeticNs506.core_arithmetic_mem_lem_176, S.combinatorics_graph_prop_lem_416.combinatorics_graph_mem_lem_184]

theorem combinatorics_graph_le_lem_2362 [Infinite K] : S.CoreArithmeticNs50 (S.computable_eq_lem_18 N) := by
  have hU := S.combinatorics_graph_prop_lem_512.combinatorics_graph_mem_lem_148 (Set.Ici (N : ℤ))
  have hV := (S.combinatorics_graph_prop_lem_416.combinatorics_graph_mem_lem_148 (Set.Iio (-N : ℤ))).2
  exact ⟨fun i => S.combinatorics_graph_mem_lem_110 N ▸ hU.1 i, fun l => ⟨S.combinatorics_graph_mem_lem_110 N ▸ hU.2 l, S.combinatorics_graph_mem_lem_90 N ▸ hV l⟩⟩

theorem combinatorics_graph_le_lem_390 : S.toCoreArithmeticNs506.suppSumProdDef N ≤ S.computable_eq_lem_18 N := by
  rw [combinatorics_graph_mem_lem_110]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Ici.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.U_zero, one_mul]

theorem combinatorics_graph_le_lem_1110 : S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-N) ≤ S.computable_eq_lem_18 N := by
  rw [combinatorics_graph_mem_lem_90]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Iio.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.zmod_eq_zero_lem_82, one_mul]

theorem combinatorics_graph_le_lem_1304 (i : ℤ) : ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-i)) = ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.suppSumProdDef i) := by
  rw [← convex_measure_prop_lem_414 (S.combinatorics_graph_prop_lem_416.tensor_liouville_prop_lem_2 1), ← convex_measure_prop_lem_414 (S.combinatorics_graph_prop_lem_512.tensor_liouville_prop_lem_2 1) (S.toCoreArithmeticNs506.suppSumProdDef i)]
  exact congrArg ConvexMeasureNs826.matrixLinearDef_900 (S.join i).symm

theorem combinatorics_graph_le_lem_724 : ConvexMeasureNs826.matrixLinearDef_900 (S.computable_eq_lem_18 N) ≤ (2 * N + 2) * ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.suppSumProdDef N) := by
  set P := (S.toCoreArithmeticNs506.suppSumProdDef N).matrixLinearDef_58 (S.u 1)
  have hP : ∀ i, ConvexMeasureNs826.matrixLinearDef_900 (P.matrixLinearDef_58 (S.π i)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.suppSumProdDef N) := fun i =>
    (ConvexMeasureNs826.core_arithmetic_le_lem_484 _ _).trans (ConvexMeasureNs826.core_arithmetic_le_lem_484 _ _)
  have le : S.computable_eq_lem_18 N ≤ S.toCoreArithmeticNs506.suppSumProdDef N ⊔ S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-N) ⊔
      (Finset.Ico (-N : ℤ) N).sup fun i => P.matrixLinearDef_58 (S.π i) := by
    refine iSup_le fun i => ?_
    by_cases h₁ : (N : ℤ) ≤ i
    · exact le_sup_of_le_left (le_sup_of_le_left ((convex_measure_le_lem_1290 _ _).trans (S.toCoreArithmeticNs506.convex_measure_le_lem_3404 h₁)))
    by_cases h₂ : i < -N
    · exact le_sup_of_le_left
        (le_sup_of_le_right ((convex_measure_le_lem_1290 _ _).trans (S.toCoreArithmeticNs506.convex_measure_le_lem_3292 h₂)))
    exact le_sup_of_le_right
      (Finset.le_sup (f := fun i => P.matrixLinearDef_58 (S.π i)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  have card : ((Finset.Ico (-N : ℤ) N).card : ℝ) = 2 * N := by
    rw [Int.card_Ico, show ((N : ℤ) - -N).toNat = 2 * N by omega]
    push_cast
    ring
  calc ConvexMeasureNs826.matrixLinearDef_900 (S.computable_eq_lem_18 N) ≤ _ := ConvexMeasureNs826.core_arithmetic_le_lem_1328 le
    _ ≤ ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.suppSumProdDef N) + ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-N)) +
        (Finset.Ico (-N : ℤ) N).card * ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.suppSumProdDef N) :=
      (ConvexMeasureNs826.core_arithmetic_le_lem_4348 _ _).trans (add_le_add (ConvexMeasureNs826.core_arithmetic_le_lem_4348 _ _) (card_le_lem_286 _ _ hP))
    _ = _ := by rw [card, S.combinatorics_graph_le_lem_1304]; ring

theorem combinatorics_graph_exists_lem_54 {ε : ℝ} (hε : 0 < ε) : ∃ N, ConvexMeasureNs826.matrixLinearDef_900 (S.computable_eq_lem_18 N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((S.toCoreArithmeticNs506.tendsto_eq_lem_504.const_mul 4).eventually (ge_mem_nhds (by rwa [mul_zero])))).exists
  refine ⟨N, (S.combinatorics_graph_le_lem_724 N).trans (le_trans ?_ h₂)⟩
  have : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  nlinarith [mul_nonneg (sub_nonneg.2 this) (ConvexMeasureNs826.matrix_le_lem_220 (S.toCoreArithmeticNs506.suppSumProdDef N))]
end CoreArithmeticNs3906
end PlacedTensorLiouville.MatrixLinearNs370
