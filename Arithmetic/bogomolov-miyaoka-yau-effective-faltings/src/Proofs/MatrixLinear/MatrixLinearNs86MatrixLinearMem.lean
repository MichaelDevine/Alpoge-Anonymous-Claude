import Proofs.CoreArithmetic.MatrixLinearNs86SumMem1014
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem matrix_linear_mem_lem_1304 : IsMatrixLinearEqPred804 := by
  intro artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 matrix_linear_iff_lem_120 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn r q hq hon
  have injDef_100 : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have sumDef_142 : ∀ j i, M.val_le_lem_110 X n i (q j) ≤ 1 := fun j =>
    (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg (by omega) (injDef_100 j) 1).1 ((sum_le_lem_1456 hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, MatrixLinearExpansionNs b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    sum_le_lem_716 hM (n := n) (i := i) Finset.univ fun j _ => core_arithmetic_le_lem_5266 hM (h j) (sumDef_142 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (core_arithmetic_eq_lem_21184 (b := b) (l j)).convex_measure_mem_lem_14 ?_
    rw [MatrixLinearExpansionNs, map_zero, sub_zero]
    refine ((sum_le_lem_1456 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (injDef_100 l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => core_arithmetic_eq_lem_21184 _) i
    exact (hM.core_arithmetic_eq_zero_lem_196 i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [core_arithmetic_eq_zero_lem_270] using ((polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (injDef_100 j) (sumDef_142 j)
  · obtain ⟨s, hs, h1, rfl⟩ := artin_galois_le_lem_818.combinatorics_graph_eq_lem_462 L Ω F t ht hg X b S M hM hB n hn y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM).1 _).1 (((sum_le_lem_1456 hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
