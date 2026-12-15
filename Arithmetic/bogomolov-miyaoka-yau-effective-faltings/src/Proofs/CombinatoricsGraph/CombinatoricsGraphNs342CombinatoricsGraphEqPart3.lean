import Proofs.CoreArithmetic.CombinatoricsGraphNs342CoreArithmetic2846

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

theorem combinatorics_graph_eq_lem_1966 : IsArtinGaloisEqPred1414 := by
  intro hCE hO hC hV hS hP L Ω F _ _ _ _ _ _ t hB X b S M hM E c hE hmid
  choose C h_step_hyp_5954 using fun e : E => hCE L Ω F t hB X b S M hM e.1 (hE e.1 e.2).1 (c e.1) (hmid e.1 e.2)
  obtain ⟨I⟩ := hO L Ω F S E C hE
  obtain ⟨sp, p, h_step_hyp_24530⟩ := hC L Ω F S E C hE I M
  have hV' := hV L Ω F t hB X b S M hM E c C I sp p hE h_step_hyp_5954 h_step_hyp_24530
  have hS' := hS L Ω F t hB X b S M hM E c C I sp p hE h_step_hyp_5954 h_step_hyp_24530
  have hP' := hP L Ω F t hB X b S M hM E c C I sp p hE h_step_hyp_5954 h_step_hyp_24530
  let new : S.CoreArithmeticNs3758 → I.coreArithmeticDef_86.ι := fun β => if h : β ∈ E then (Sum.inr ⟨β, h⟩ : S.ι ⊕ E) else Sum.inl β.1
  have newE : ∀ e : E, new e.1 = (Sum.inr e : S.ι ⊕ E) := by
    intro e
    show (if h : e.1 ∈ E then (Sum.inr ⟨e.1, h⟩ : S.ι ⊕ E) else Sum.inl e.1.1) = _
    rw [dif_pos e.2]
  let emb : M.CoreArithmeticNs40 (M.matrix_linear_eq_lem_220 I sp p) :=
    { ι := ⟨Sum.inl, Sum.inl_injective⟩
      up := ⟨S.core_arithmetic_eq_lem_15082 C, fun β β' h => core_arithmetic_eq_lem_3534 S E C h⟩
      fst := fun β => rfl
      combinatorics_graph_eq_lem_462 := by
        rintro ⟨j, P⟩ i (h : j = Sum.inl i)
        subst h
        exact ⟨⟨i, P⟩, rfl⟩
      genus := fun i => rfl
      v := fun i => rfl
      ord := fun β a => rfl }
  refine ⟨I.coreArithmeticDef_86, M.matrix_linear_eq_lem_220 I sp p, emb, new, ⟨hV'.1, hS', hP', hV'.2⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    rintro (i | e)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨e.1, e.2, newE e⟩
  ·
    intro β hβ
    have hn := newE ⟨β, hβ⟩
    refine ⟨fun i h => ?_, ?_, ?_⟩
    · rw [hn] at h
      exact Sum.inl_ne_inr h
    · rw [hn]
      exact (C ⟨β, hβ⟩).line.genus
    · rw [hn]
      unfold MatrixLinearNs2202.val
      rw [Finset.card_eq_two]
      refine ⟨S.coreArithmeticDef_18 C ⟨β, hβ⟩ none, S.coreArithmeticDef_18 C ⟨β, hβ⟩ (some 0), fun h => ?_, ?_⟩
      · have := (core_arithmetic_eq_lem_24032 S E C h).2
        simp at this
      ext γ
      constructor
      · intro h
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
        rcases h_step_hyp_24530.cases γ with ⟨β', rfl⟩ | ⟨e', l, rfl⟩
        · exact absurd h2 (fun h => Sum.inl_ne_inr h)
        · have he : e' = ⟨β, hβ⟩ := Sum.inr_injective h2
          subst he
          rcases (h_step_hyp_24530.nodes.2 _ l).1 h1 with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · intro h
        apply Finset.mem_filter.mpr
        rcases Finset.mem_insert.mp h with h | h
        · subst h
          exact ⟨(h_step_hyp_24530.nodes.2 _ _).2 (Or.inl rfl), rfl⟩
        · have h' := Finset.mem_singleton.mp h
          subst h'
          exact ⟨(h_step_hyp_24530.nodes.2 _ _).2 (Or.inr rfl), rfl⟩
  ·
    intro β hβ β' hβ' h
    rw [newE ⟨β, hβ⟩, newE ⟨β', hβ'⟩] at h
    exact congrArg Subtype.val (Sum.inr_injective h)
  ·
    intro β
    exact h_step_hyp_24530.nodes.1 β
  ·
    intro i
    unfold MatrixLinearNs2202.val
    symm
    refine Finset.card_bij (fun β _ => (S.core_arithmetic_eq_lem_15082 C β : I.coreArithmeticDef_86.CoreArithmeticNs3758)) ?_ ?_ ?_
    · intro β hβ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
      exact Finset.mem_filter.mpr ⟨(h_step_hyp_24530.nodes.1 β).2 h1, congrArg Sum.inl h2⟩
    · intro β _ β' _ h
      exact core_arithmetic_eq_lem_3534 S E C h
    · intro γ hγ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
      rcases h_step_hyp_24530.cases γ with ⟨β', rfl⟩ | ⟨e', l, rfl⟩
      · exact ⟨β', Finset.mem_filter.mpr ⟨(h_step_hyp_24530.nodes.1 β').1 h1, Sum.inl_injective h2⟩, rfl⟩
      · exact absurd h2 (fun h => Sum.inr_ne_inl h)
  ·
    intro β h h'
    exact I.keep β h h'
  ·
    intro β hβ
    have h1 := I.head ⟨β, hβ⟩
    have h2 := I.tail ⟨β, hβ⟩
    refine ⟨?_, ?_⟩
    · show (I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C β)).1 = new β
      rw [h1, newE ⟨β, hβ⟩]
      rfl
    · show (I.matrix_linear_eq_lem_3368 (S.core_arithmetic_eq_lem_15082 C (S.matrix_linear_eq_lem_3368 β))).1 = new β
      rw [h2, newE ⟨β, hβ⟩]
      rfl
  ·
    intro β
    exact h_step_hyp_24530.core_arithmetic_eq_lem_15082 β
  ·
    intro β hβ
    have := (h_step_hyp_5954 ⟨β, hβ⟩).mid
    show M.IsCoreArithmeticLePred340 b.1 β (c β) ((M.matrix_linear_eq_lem_220 I sp p).v (new β))
    rw [newE ⟨β, hβ⟩]
    exact this

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
