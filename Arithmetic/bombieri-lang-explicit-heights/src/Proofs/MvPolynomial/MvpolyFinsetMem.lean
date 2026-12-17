module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation42

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs47

open Classical in
private theorem aux_mem_lem_835 (X : AuxStruct121) {τ : Type} [Fintype τ] (S : AuxNs343 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (j : S.U) (h : ¬∃ k, a k = j.1) : (Sum.inl j.1 : S.γ ⊕ τ) ∈ aux_sym_8958 X S a := by
  push Not at h
  simp [aux_sym_8958, Finset.mem_disjSum, Finset.mem_filter, j.2, h]

private theorem aux_mem_lem_741 (X : AuxStruct121) {τ : Type} [Fintype τ] (S : AuxNs343 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (t : τ) (h : (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T) : (Sum.inr t : S.γ ⊕ τ) ∈ aux_sym_8958 X S a := by
  simp [aux_sym_8958, Finset.mem_disjSum, Finset.mem_filter, h]

open Classical in
private def aux_sym_8614 (X : AuxStruct121) {τ : Type} [Fintype τ] (S : AuxNs343 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.U ⊕ S.T → aux_sym_8958 X S a ⊕ (Fin X.m ⊕ Fin X.s)
  | .inl j => if h : ∃ k, a k = j.1 then .inr (.inl h.choose) else .inl ⟨.inl j.1, aux_mem_lem_835 X S a j h⟩
  | .inr ⟨.inl i, _⟩ => .inr (.inr i)
  | .inr ⟨.inr t, ht⟩ => .inl ⟨.inr t, aux_mem_lem_741 X S a t ht⟩

private theorem aux_injective_lem_202 (X : AuxStruct121) {τ : Type} [Fintype τ] (S : AuxNs343 (Fin X.s ⊕ τ))
    (a : Fin X.m → S.γ) : Function.Injective (aux_sym_8614 X S a) := by
  rintro (j | ⟨i | t, hi⟩) (j' | ⟨i' | t', hi'⟩) he <;> simp only [aux_sym_8614] at he
  · by_cases h : ∃ k, a k = j.1 <;> by_cases h' : ∃ k, a k = j'.1 <;> simp only [h, h', dite_true, dite_false,
      reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at he
    · exact congrArg Sum.inl (Subtype.ext (h.choose_spec.symm.trans (he ▸ h'.choose_spec)))
    · exact congrArg Sum.inl (Subtype.ext he)
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp only [Sum.inr.injEq] at he
    subst he; rfl
  · simp at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp at he
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sum.inr.injEq] at he
    subst he; rfl

theorem aux_lem_31397 : algHomAevalDef_2 := by
  intro X g τ _ S a K' _ _ _ x' hX _ _ heq hind
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hsum := AlgebraicIndependent.sumElim_comp hy hind
  have hcomp := hsum.comp (aux_sym_8614 X S a) (aux_injective_lem_202 X S a)
  convert hcomp using 1
  funext l
  rcases l with j | ⟨i | t, hi⟩
  · by_cases h : ∃ k, a k = j.1
    · have hnot : Sum.inl j.1 ∉ aux_sym_8958 X S a := by
        intro hm
        simp only [aux_sym_8958, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
        obtain ⟨k, hk⟩ := h
        exact hm.2 k hk
      have h0 := heq _ hnot
      simp only [mvpolyDef_71, Sum.elim_inl, Sum.elim_inr, h, dite_true, map_sub, aeval_X,
        Function.comp_apply, AuxStruct121.y, sub_eq_zero] at h0
      simpa [auxDef_4060, auxDef_10540, aux_sym_8614, h, AuxStruct121.y] using h0
    · simp [auxDef_4060, auxDef_10540, aux_sym_8614, h]
  · simp [auxDef_4060, auxDef_4307, aux_sym_8614, AuxStruct121.y]
  · simp [auxDef_4060, auxDef_4307, aux_sym_8614]

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
