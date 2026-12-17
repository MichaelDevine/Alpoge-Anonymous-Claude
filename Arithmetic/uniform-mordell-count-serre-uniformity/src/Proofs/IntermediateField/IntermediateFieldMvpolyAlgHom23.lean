module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation42

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs47

private theorem aux_lem_28961 {e : ℕ} {σ K : Type} [Field K] [CharZero K] {t : σ → K}
    (h : aux_sym_6190 e t) : ¬ AlgebraicIndependent ℚ t := by
  obtain ⟨H, hH, -, he⟩ := h
  intro hind
  have aux_sym_5944 : AlgebraicIndependent ℤ t := hind.restrictScalars (Int.cast_injective (α := ℚ))
  exact hH (aux_sym_5944 (by rw [he, map_zero]))

private theorem option_lem_19 (X : AuxStruct121) (k : X.γ) :
    (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) =
      Sum.elim X.T (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ∘
        fun o => o.elim (Sum.inr none) (Sum.elim (fun i => Sum.inr (some i)) Sum.inl) := by
  funext o
  rcases o with _ | _ | _ <;> rfl

theorem aux_lem_6882 : auxDef_10891 := by
  intro X g hX k
  by_contra aux_sym_6778
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hcj : AlgebraicIndependent ℚ (X.c ∘ X.j) := hy.comp Sum.inl Sum.inl_injective
  have h_step_2570 : Transcendental (Algebra.adjoin ℚ (Set.range (X.c ∘ X.j))) (X.c k) :=
    Transcendental.of_tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _) aux_sym_6778
  have hu := (AlgebraicIndependent.option_iff (x := X.c ∘ X.j) (a := X.c k)).2 ⟨hcj, h_step_2570⟩
  have hmem : ∀ x ∈ Set.range (X.c ∘ X.j) ∪ {X.c k}, x ∈ X.κ := by
    rw [hX.base]
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    · rw [Set.mem_singleton_iff.1 h]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hrange : Set.range (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ⊆
      Set.range (algebraMap X.κ X.K) := by
    rintro _ ⟨o, rfl⟩
    refine ⟨⟨_, hmem _ ?_⟩, rfl⟩
    rcases o with _ | i
    · exact Or.inr rfl
    · exact Or.inl ⟨i, rfl⟩
  have aux_sym_3246 := hu.sumElim_of_tower hrange X.basis.1
  have hH : aux_sym_9536 g X.y (X.c k) := hX.size.1 k
  apply aux_lem_28961 hH
  rw [option_lem_19]
  refine aux_sym_3246.comp _ ?_
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
