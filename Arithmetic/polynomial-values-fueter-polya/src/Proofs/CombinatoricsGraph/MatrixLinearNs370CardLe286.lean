module

public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphEq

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

theorem combinatorics_graph_mem_lem_110 : S.computable_eq_lem_18 N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, IsSubmoduleAbsExistsPred2 (S.U m * S.π l) := S.combinatorics_graph_prop_lem_512.combinatorics_graph_mem_lem_184 _

theorem combinatorics_graph_mem_lem_90 : S.computable_eq_lem_18 N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, IsSubmoduleAbsExistsPred2 (S.V m * S.π l) := by
  rw [computable_eq_lem_18, S.join]
  exact S.combinatorics_graph_prop_lem_416.combinatorics_graph_mem_lem_184 _

theorem combinatorics_graph_le_lem_2362 [Infinite K] : S.CoreArithmeticNs50 (S.computable_eq_lem_18 N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [combinatorics_graph_mem_lem_110]
    exact (S.combinatorics_graph_prop_lem_512.combinatorics_graph_mem_lem_148 _).1 i
  · rw [combinatorics_graph_mem_lem_110]
    exact (S.combinatorics_graph_prop_lem_512.combinatorics_graph_mem_lem_148 _).2 l
  · rw [combinatorics_graph_mem_lem_90]
    exact (S.combinatorics_graph_prop_lem_416.combinatorics_graph_mem_lem_148 _).2 l

theorem combinatorics_graph_le_lem_390 : S.toCoreArithmeticNs506.suppSumProdDef N ≤ S.computable_eq_lem_18 N := by
  rw [combinatorics_graph_mem_lem_110]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])

theorem combinatorics_graph_le_lem_1110 : S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-N) ≤ S.computable_eq_lem_18 N := by
  rw [combinatorics_graph_mem_lem_90]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.zmod_eq_zero_lem_82, one_mul])

theorem combinatorics_graph_le_lem_1304 (i : ℤ) : ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-i)) = ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.suppSumProdDef i) := by
  rw [← convex_measure_prop_lem_414 (S.combinatorics_graph_prop_lem_416.tensor_liouville_prop_lem_2 1), ← convex_measure_prop_lem_414 (S.combinatorics_graph_prop_lem_512.tensor_liouville_prop_lem_2 1) (S.toCoreArithmeticNs506.suppSumProdDef i)]
  exact congrArg ConvexMeasureNs826.matrixLinearDef_900 (S.join i).symm

theorem combinatorics_graph_le_lem_724 : ConvexMeasureNs826.matrixLinearDef_900 (S.computable_eq_lem_18 N) ≤ (2 * N + 2) * ConvexMeasureNs826.matrixLinearDef_900 (S.toCoreArithmeticNs506.suppSumProdDef N) := by
  let P : ℤ → M.Sub Unit := fun i => ((S.toCoreArithmeticNs506.suppSumProdDef N).matrixLinearDef_58 (S.u 1)).matrixLinearDef_58 (S.π i)
  have le : S.computable_eq_lem_18 N ≤ S.toCoreArithmeticNs506.suppSumProdDef N ⊔ S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im : P i ≤ IsSubmoduleAbsExistsPred2 (S.π i) := Sub.core_arithmetic_le_lem_2282 _ le_top
    rcases le_or_gt (N : ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.toCoreArithmeticNs506.core_arithmetic_le_lem_3818 (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N : ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.toCoreArithmeticNs506.core_arithmetic_le_lem_3818 (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := card_le_lem_286 (Finset.Ico (-N : ℤ) N) P fun i =>
    (ConvexMeasureNs826.core_arithmetic_le_lem_484 _ _).trans (ConvexMeasureNs826.core_arithmetic_le_lem_484 _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at h₁
  push_cast at h₁
  linarith [ConvexMeasureNs826.core_arithmetic_le_lem_1328 le, ConvexMeasureNs826.core_arithmetic_le_lem_4348 (S.toCoreArithmeticNs506.suppSumProdDef N ⊔ S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-N)) ((Finset.Ico (-N : ℤ) N).sup P),
    ConvexMeasureNs826.core_arithmetic_le_lem_4348 (S.toCoreArithmeticNs506.suppSumProdDef N) (S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-N)), S.combinatorics_graph_le_lem_1304 N]

theorem combinatorics_graph_exists_lem_54 {ε : ℝ} (hε : 0 < ε) : ∃ N, ConvexMeasureNs826.matrixLinearDef_900 (S.computable_eq_lem_18 N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.toCoreArithmeticNs506.tendsto_eq_lem_504.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have h₃ : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := ConvexMeasureNs826.matrix_le_lem_220 (S.toCoreArithmeticNs506.suppSumProdDef N)
  exact ⟨N, by nlinarith [S.combinatorics_graph_le_lem_724 N]⟩
end CoreArithmeticNs3906
end PlacedTensorLiouville.MatrixLinearNs370
