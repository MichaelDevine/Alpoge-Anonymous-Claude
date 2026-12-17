import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem aux_decl_656 : auxDef_3645 := by
  intro AuxStruct114 K L Ω F _ _ _ _ _ _ t ht X b S M hP s W U hs hW hU h
  have hM := K.fill L Ω F t ht X b S M hP
  obtain ⟨r, e, he, hon⟩ := hM.dim s W hs hW
  have em : ∀ j, e j ∈ W := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  have aux_sym_1143 : ∀ j i, M.v i (e j * s i) ≤ 1 := fun j i =>
    (Finset.le_sup (f := fun i => M.v i (e j * s i)) (Finset.mem_univ i)).trans ((aux_lem_31098 hon).1 j).le
  have comb : ∀ (l : Fin r → L) i, M.v i ((∑ j, algebraMap L Ω (l j) • e j) * s i) ≤ 1 ∧
      M.red i ((∑ j, algebraMap L Ω (l j) • e j) * s i) = (∑ j, l j • fun i => M.red i (e j * s i)) i := fun l i => by
    have a := fun j => aux_sym_925 hM (aux_sym_9106 (l j)) (aux_sym_1143 j i)
    simpa only [Finset.sum_mul, smul_mul_assoc, Finset.sum_apply, Pi.smul_apply, fun j => (a j).2] using
      (hM.toAuxStruct159.sum_lem_128 Finset.univ _ fun j _ => (a j).1).symm
  have li : LinearIndependent L fun j i => M.red i (e j * s i) := Fintype.linearIndependent_iff.2 fun l hl j => by
    refine (aux_sym_9106 (b := b) (l j)).aux_lem_392 ?_
    rw [aux_sym_7087, map_zero, sub_zero]
    refine ((aux_lem_31098 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun i _ => ?_)
    exact (hM.aux_sym_2057 i _ (comb l i).1).1 ((comb l i).2.trans (congrFun hl i))
  have le : Submodule.span L (Set.range fun j i => M.red i (e j * s i)) ≤ U :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h _ (em j) (aux_sym_1143 j))
  have e1 : finrank Ω (Submodule.span Ω (Set.range e)) ≤ _ :=
    (finrank_range_le_card e).trans (finrank_span_eq_card li).ge
  rw [he] at e1
  refine ⟨e1.trans (Submodule.finrank_mono le), fun h' y hy => ?_⟩
  obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1
    ((Submodule.eq_of_le_of_finrank_le le (h'.trans e1)).ge hy)
  exact ⟨_, W.sum_mem fun j _ => W.smul_mem _ (em j), comb l⟩

end aux_sym_5167.AuxNs6291.AuxNs6143
