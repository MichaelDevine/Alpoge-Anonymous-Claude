import Proofs.Scheme.SchemeIntermediateFieldNumberField34

namespace aux_sym_5167.AuxNs99.aux_sym_5586
open aux_sym_6463.V
open scoped Classical

theorem aux_lem_26753 (h : AuxStruct319) : finsetDef_16 := by
  intro K L _ _ _ _ _ _ W hW U s F hU hs ⟨x₀, hx₀, h_step_16959⟩ hO hV
  obtain ⟨f, aux_sym_6746, hc, hl⟩ := h.join K L W hW (s.filter (Transcendental K)) ⟨x₀, Finset.mem_filter.2 ⟨hx₀, h_step_16959⟩⟩
    fun x hx => (Finset.mem_filter.1 hx).2
  have comp : ∀ V ∈ aux_decl_481 W f, (∀ x ∈ s, x ∈ V.V) → F ∈ V.V := fun V m H => by
    rw [hc] at m
    obtain ⟨x, hx, m⟩ := Set.mem_iUnion₂.1 m
    exact hV V H x (Finset.mem_filter.1 hx).1 m
  by_cases mv : AuxNs3684 K U f
  · exact comp ⟨U, hU, f, mv⟩ mv hs
  obtain ⟨-, -, -, hb, hQ⟩ := h.basic K L W hW
  have lw := h.fld_2605 K L W hW f aux_sym_6746
  have mem : ∀ U' : ValuationSubring L, AuxNs4698 W U' → aux_decl_367 W f U' = aux_decl_367 W f U → ∀ x ∈ s, x ∈ U' := by
    intro U' hU' e x hx
    by_cases aux_sym_4382 : Transcendental K x
    · refine (lw U' hU').2.2.1 (e ▸ ?_)
      obtain m | m := hl U hU x (Finset.mem_filter.2 ⟨hx, aux_sym_4382⟩)
      · exact m
      · have x0 : x ≠ 0 := fun z => aux_sym_4382 (z ▸ isAlgebraic_zero)
        have v1 := (U.valuation_le_one_iff _).2 ((lw U hU).2.2.1 m)
        have v2 := (U.valuation_le_one_iff _).2 (hs x hx)
        have := (lw U hU).2.2.2.1 _ m (le_antisymm v1 (by
          rw [map_inv₀]; exact (one_le_inv₀ ((Valuation.pos_iff _).2 x0)).2 v2))
        rwa [inv_inv] at this
    · obtain ⟨a, rfl⟩ : ∃ a, algebraMap K L a = x := by
        by_contra c
        exact aux_sym_4382 (of_alg_hom_lem_20 (not_exists.1 c))
      exact (hU' a).2 ((hU a).1 (hs _ hx))
  refine (lw U hU).2.2.1 (h.locality K L W hW f aux_sym_6746 U hU mv F (fun b m e => ?_) fun Q e => ?_)
  · exact comp b.1 m fun x hx => (((hb b).2 x).2.1.1 (mem _ (hb b).1 e x hx)).1
  · exact hO Q.1.valuationSubring (fun c => alg_hom_le_lem_19 Q c) fun x hx => (((hQ Q).2 x).2.1.1 (mem _ (hQ Q).1 e x hx)).1

end aux_sym_5167.AuxNs99.aux_sym_5586
