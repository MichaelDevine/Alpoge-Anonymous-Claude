import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open ArtinGaloisNs1868.V
open scoped Classical

theorem core_arithmetic_eq_lem_20670 (h : SchemesCurvesStruct276) : IsSchemesCurvesExistsPred6 := by
  intro K L _ _ _ _ _ _ W hW U s F hU hs ⟨x₀, hx₀, h_step_hyp_19174⟩ hO hV
  obtain ⟨f, matrix_linear_eq_zero_of_norm_lem_2, hc, hl⟩ := h.join K L W hW (s.filter (Transcendental K)) ⟨x₀, Finset.mem_filter.2 ⟨hx₀, h_step_hyp_19174⟩⟩
    fun x hx => (Finset.mem_filter.1 hx).2
  have comp : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (∀ x ∈ s, x ∈ V.V) → F ∈ V.V := fun V m H => by
    rw [hc] at m
    obtain ⟨x, hx, m⟩ := Set.mem_iUnion₂.1 m
    exact hV V H x (Finset.mem_filter.1 hx).1 m
  by_cases mv : ConvexMeasureNs1152 K U f
  · exact comp ⟨U, hU, f, mv⟩ mv hs
  obtain ⟨-, -, -, hb, hQ⟩ := h.basic K L W hW
  have lw := h.val_fld_5898 K L W hW f matrix_linear_eq_zero_of_norm_lem_2
  have mem : ∀ U' : ValuationSubring L, WittSubspaceWeightNs2 W U' → core_arithmetic_eq_lem_236 W f U' = core_arithmetic_eq_lem_236 W f U → ∀ x ∈ s, x ∈ U' := by
    intro U' hU' e x hx
    by_cases core_arithmetic_eq_lem_9912 : Transcendental K x
    · refine (lw U' hU').2.2.1 (e ▸ ?_)
      obtain m | m := hl U hU x (Finset.mem_filter.2 ⟨hx, core_arithmetic_eq_lem_9912⟩)
      · exact m
      · have x0 : x ≠ 0 := fun z => core_arithmetic_eq_lem_9912 (z ▸ isAlgebraic_zero)
        have v1 := (U.valuation_le_one_iff _).2 ((lw U hU).2.2.1 m)
        have v2 := (U.valuation_le_one_iff _).2 (hs x hx)
        have := (lw U hU).2.2.2.1 _ m (le_antisymm v1 (by
          rw [map_inv₀]; exact (one_le_inv₀ ((Valuation.pos_iff _).2 x0)).2 v2))
        rwa [inv_inv] at this
    · obtain ⟨a, rfl⟩ : ∃ a, algebraMap K L a = x := by
        by_contra c
        exact core_arithmetic_eq_lem_9912 (deg_le_lem_8 (not_exists.1 c))
      exact (hU' a).2 ((hU a).1 (hs _ hx))
  refine (lw U hU).2.2.1 (h.locality K L W hW f matrix_linear_eq_zero_of_norm_lem_2 U hU mv F (fun b m e => ?_) fun Q e => ?_)
  · exact comp b.1 m fun x hx => (((hb b).2 x).2.1.1 (mem _ (hb b).1 e x hx)).1
  · exact hO Q.1.valuationSubring (fun c => abs_le_lem_1042 Q c) fun x hx => (((hQ Q).2 x).2.1.1 (mem _ (hQ Q).1 e x hx)).1

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
