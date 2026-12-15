import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem artin_galois_eq_lem_3930 : IsMatrixLinearEqPred804 := by
  intro hA hM hF hL L Ω F _ _ _ _ _ _ t hb hg X b S M hm h_step_hyp_22738 r q mvpoly_poly_submodule_exists_lem_6 hon
  have hV := hm.toCoreArithmeticNs1792
  obtain ⟨-, -, -, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := hF L Ω F t hb hg X b S M hm
  have f2 := (hL L Ω F t hb hg X b S M hm).2
  have hq : ∀ j, q j ∈ X.R 2 0 := fun j => mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hle : ∀ y ∈ X.R 2 0, ∀ i, M.val_le_lem_110 X 2 i y ≤ IsAbsExistsPred188 X 2 b.1 y := fun y hy i => by
    rw [linear_recurrence_eq_lem_836 2 one_le_two y hy]
    exact le_sup (f := fun i => M.val_le_lem_110 X 2 i y) (mem_univ i)
  have h1 : ∀ j i, M.val_le_lem_110 X 2 i (q j) ≤ 1 := fun j i => (hle _ (hq j) i).trans (hon.apply j).le
  have comb : ∀ (a : Fin r → Ω) (η : Fin r → L), (∀ j, b.1 (a j - algebraMap L Ω (η j)) < 1) →
      (∀ i, M.val_le_lem_110 X 2 i (∑ j, a j • q j) ≤ 1) ∧ M.norm_le_lem_972 X 2 (∑ j, a j • q j) = ∑ j, η j • M.norm_le_lem_972 X 2 (q j) := by
    intro a η h
    have h2 : ∀ i, ∀ j ∈ univ, M.v i ((a j • q j) / X.D (M.z i) ^ (2 : ℤ)) ≤ 1 := fun i j _ => by
      have := b.1.map_add_le (h j).le (b.artin_galois_exists_lem_4 (η j))
      rw [sub_add_cancel] at this
      rw [Algebra.smul_def, mul_div_assoc, map_mul, hV.ext]
      exact mul_le_one' this (h1 j i)
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · rw [ComplexAnalyticNs64.val_le_lem_110, sum_div]
      exact (M.v i).map_sum_le (h2 i)
    · rw [ComplexAnalyticNs64.norm_le_lem_972, sum_div, (hV.sum_eq_lem_1344 _ _ (h2 i)).1, Finset.sum_apply]
      exact sum_congr rfl fun j _ => congrFun (f2 _ _ _ (h1 j) (h j)) i
  refine ⟨h1, Fintype.linearIndependent_iff.2 fun g hg j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · obtain ⟨c1, c2⟩ := comb (fun j => algebraMap L Ω (g j)) g fun j => by simp
    have matrix_linear_eq_lem_12938 : IsAbsExistsPred188 X 2 b.1 (∑ j, algebraMap L Ω (g j) • q j) < 1 := by
      rw [linear_recurrence_eq_lem_836 2 one_le_two _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hq j)),
        Finset.sup_lt_iff (by exact zero_lt_one)]
      exact fun i _ => (hV.core_arithmetic_eq_zero_lem_196 i _ (c1 i)).1 (congrFun (c2.trans hg) i)
    rw [hon] at matrix_linear_eq_lem_12938
    by_contra h
    exact (b.core_arithmetic_le_lem_50 h).not_lt ((le_sup (f := fun j => b.1 (algebraMap     L Ω (g j))) (mem_univ j)).trans_lt matrix_linear_eq_lem_12938)
  · rintro _ ⟨j, rfl⟩
    have := (linear_recurrence_eq_lem_360 2 0 fun x hx => (hx rfl).elim).1 _ (hq j) (h1 j)
    rwa [show M.push 0 = 0 from funext M.core_arithmetic_eq_zero_lem_270] at this
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2, rfl⟩ := hM.combinatorics_graph_eq_lem_462 L Ω F t hb hg X b S M hm h_step_hyp_22738 2 le_rfl y hy
    obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 y (mvpoly_poly_submodule_exists_lem_6 ▸ core_arithmetic_le_lem_1694)
    rw [hon] at y2
    choose η hη using fun j => (hA.mean L Ω t hb).residue b (a j)
      ((le_sup (f := fun j => b.1 (a j)) (mem_univ j)).trans y2)
    rw [(comb a η hη).2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
