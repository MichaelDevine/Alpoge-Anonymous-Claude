import Proofs.Finrank.FinrankNnrealFinsetEq
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_16069 : auxDef_5940 := by
  intro aux_sym_2765 aux_sym_6762 aux_sym_1168 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn r q hq hon
  have aux_sym_7848 : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have aux_sym_2212 : ∀ j i, M.aux_sym_4658 X n i (q j) ≤ 1 := fun j =>
    (aux_lem_17857 hM aux_sym_6762 ht hg (by omega) (aux_sym_7848 j) 1).1 ((aux_lem_31098 hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, aux_sym_7087 b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    sum_le_of_finset_lem_56 hM (n := n) (i := i) Finset.univ fun j _ => aux_le_lem_8189 hM (h j) (aux_sym_2212 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (aux_sym_9106 (b := b) (l j)).aux_lem_392 ?_
    rw [aux_sym_7087, map_zero, sub_zero]
    refine ((aux_lem_31098 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (aux_sym_7848 l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => aux_sym_9106 _) i
    exact (hM.aux_sym_2057 i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [aux_eq_zero_lem_553] using ((aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (aux_sym_7848 j) (aux_sym_2212 j)
  · obtain ⟨s, hs, h1, rfl⟩ := aux_sym_2765.aux_sym_1139 L Ω F t ht hg X b S M hM hB n hn y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((aux_sym_1168 L Ω F t ht hg X b S M hM).1 _).1 (((aux_lem_31098 hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end aux_sym_5167.AuxNs6291.AuxNs253
