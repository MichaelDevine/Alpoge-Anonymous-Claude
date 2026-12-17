import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_10911 : auxDef_354 := by
  intro cl k F _ _ _ _ X
  have hM := cl.aux_sym_7194
  have hA := cl.aux_sym_3120
  have hloc : ∀ (P : aux_sym_9762 k F) n f, f ∈ aux_decl_367 P n ↔ P.aux_decl_218 n f := by
    intro P n f
    refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact P.aux_sym_10205 n
    | add f g _ _ hf hg => exact hA k F P n f g hf hg
    | smul c f _ hf =>
      rw [Algebra.smul_def]
      simpa using P.aux_sym_1014 hM (P.aux_sym_1816 cl.fld_124 c) hf
  refine ⟨hloc, fun E => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext f
    rw [cl.aux_sym_3971, Submodule.mem_iInf]
    exact forall_congr' fun P => (hloc P _ f).symm
  · intro E' f hf f' hf'
    rw [cl.aux_sym_3971] at hf hf' ⊢
    intro P
    rw [Finsupp.add_apply, neg_add]
    exact P.aux_sym_1014 hM (hf P) (hf' P)
  · intro f
    by_cases hf : f = 0
    · simp [hf, aux_sym_9762.aux_decl_218]
    · refine ((cl.fld_2726 k F f hf).union E.support.finite_toSet).subset ?_
      intro P hP
      simp only [Set.mem_setOf_eq] at hP
      by_contra aux_sym_8036
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
        not_not] at aux_sym_8036
      obtain ⟨h1, h2⟩ := aux_sym_8036
      exact hP (Or.inr (by omega))
  · intro hg
    have rr := cl.aux_sym_3234 k F X E
    have hpos : 0 < finrank k (aux_sym_2217 k E) := by omega
    have aux_sym_8036 : aux_sym_2217 k E ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, hf, aux_sym_706⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
    exact ⟨f, hf, aux_sym_706⟩
  · intro hg P
    have nb := cl.fld_2718 k F E P hg
    have : FiniteDimensional k (aux_sym_2217 k (E - Finsupp.single P 1)) := cl.fld_1753 k F _
    have hnot : ¬ aux_sym_2217 k E ≤ aux_sym_2217 k (E - Finsupp.single P 1) := fun hle => by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnot
    have aux_sym_706 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
    refine ⟨f, hf, aux_sym_706, ?_⟩
    rw [cl.aux_sym_3971] at hf hf'
    obtain ⟨Q, hQ⟩ := not_forall.1 hf'
    have hQP : Q = P := by
      by_contra aux_sym_8036
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm aux_sym_8036] using hf Q
    subst hQP
    have h1 := (Q.aux_iff_lem_967 aux_sym_706).1 (hf Q)
    have h2 : ¬ (-((E - Finsupp.single Q 1 : AuxNs84 k F) Q) ≤ Q.aux_sym_61 f) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  · intro f hf aux_sym_706 T
    have aux_sym_2075 := cl.fld_2902 k F f aux_sym_706
    rw [cl.aux_sym_3971] at hf
    have hnn : ∀ P, 0 ≤ (aux_decl_448 k f + E) P := fun P => by
      rw [Finsupp.add_apply, aux_sym_171 cl.fld_2726 aux_sym_706]
      have := (P.aux_iff_lem_967 aux_sym_706).1 (hf P)
      omega
    have hsum : ∑ P ∈ T, (P.aux_sym_61 f + E P) = ∑ P ∈ T, (aux_decl_448 k f + E) P := Finset.sum_congr rfl fun P _ => by
      rw [Finsupp.add_apply, aux_sym_171 cl.fld_2726 aux_sym_706]
    have aux_sym_8921 : E.aux_sym_377 = (aux_decl_448 k f + E).aux_sym_377 := by rw [aux_lem_25787, aux_sym_2075, zero_add]
    rw [hsum, aux_sym_8921]
    calc ∑ P ∈ T, (aux_decl_448 k f + E) P = ∑ P ∈ T.filter (· ∈ (aux_decl_448 k f + E).support), (aux_decl_448 k f + E) P := by
          rw [Finset.sum_filter_of_ne]
          intro P _ h
          exact Finsupp.mem_support_iff.2 h
      _ ≤ ∑ P ∈ (aux_decl_448 k f + E).support, (aux_decl_448 k f + E) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => (Finset.mem_filter.1 hP).2) (fun P _ _ => hnn P)
      _ = (aux_decl_448 k f + E).aux_sym_377 := rfl
  · intro hg P h
    have hb : X.R 1 (-E) = ⊥ := cl.fld_544 k F (1 • X.K + -E) (by
      rw [aux_lem_25787, aux_eq_lem_11932, one_mul, aux_eq_lem_6122, cl.fld_1093 k F X]
      omega)
    have h_step_35907 := (cl.aux_sym_982 k F X E {P} fun _ => h).2 (by
      intro q hq
      rw [hb, Submodule.mem_bot] at hq
      subst hq
      simp [Frame.aux_sym_81, aux_sym_9762.aux_decl_4, aux_sym_9762.aux_sym_210])
    obtain ⟨f, h1, h2⟩ := h_step_35907
    exact ⟨f, h1 P (Finset.mem_singleton_self P), fun P' hP' => h2 P' (by simpa using hP')⟩

end aux_sym_5167.AuxNs6291.AuxNs417
