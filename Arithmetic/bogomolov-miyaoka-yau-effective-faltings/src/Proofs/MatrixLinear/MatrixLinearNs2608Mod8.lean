import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem valDef_8 : IsMatrixLinearEqPred446 := by
  intro PolynomialRingsNs712 K L Ω F _ _ _ _ _ _ t ht X b S M hP s W U hs hW hU h
  have hM := K.fill L Ω F t ht X b S M hP
  obtain ⟨r, e, he, hon⟩ := hM.dim s W hs hW
  have em : ∀ j, e j ∈ W := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  have matrixLinearDef_166 : ∀ j i, M.v i (e j * s i) ≤ 1 := fun j i =>
    (Finset.le_sup (f := fun i => M.v i (e j * s i)) (Finset.mem_univ i)).trans ((sum_le_lem_1456 hon).1 j).le
  have comb : ∀ (l : Fin r → L) i, M.v i ((∑ j, algebraMap L Ω (l j) • e j) * s i) ≤ 1 ∧
      M.red i ((∑ j, algebraMap L Ω (l j) • e j) * s i) = (∑ j, l j • fun i => M.red i (e j * s i)) i := fun l i => by
    have a := fun j => matrix_linear_eq_lem_886 hM (core_arithmetic_eq_lem_21184 (l j)) (matrixLinearDef_166 j i)
    simpa only [Finset.sum_mul, smul_mul_assoc, Finset.sum_apply, Pi.smul_apply, fun j => (a j).2] using
      (hM.toCoreArithmeticNs1792.sum_eq_lem_1344 Finset.univ _ fun j _ => (a j).1).symm
  have li : LinearIndependent L fun j i => M.red i (e j * s i) := Fintype.linearIndependent_iff.2 fun l hl j => by
    refine (core_arithmetic_eq_lem_21184 (b := b) (l j)).convex_measure_mem_lem_14 ?_
    rw [MatrixLinearExpansionNs, map_zero, sub_zero]
    refine ((sum_le_lem_1456 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun i _ => ?_)
    exact (hM.core_arithmetic_eq_zero_lem_196 i _ (comb l i).1).1 ((comb l i).2.trans (congrFun hl i))
  have le : Submodule.span L (Set.range fun j i => M.red i (e j * s i)) ≤ U :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h _ (em j) (matrixLinearDef_166 j))
  have e1 : finrank Ω (Submodule.span Ω (Set.range e)) ≤ _ :=
    (finrank_range_le_card e).trans (finrank_span_eq_card li).ge
  rw [he] at e1
  refine ⟨e1.trans (Submodule.finrank_mono le), fun h' y hy => ?_⟩
  obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1
    ((Submodule.eq_of_le_of_finrank_le le (h'.trans e1)).ge hy)
  exact ⟨_, W.sum_mem fun j _ => W.smul_mem _ (em j), comb l⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
