import Proofs.Measure.MeasureZmodExp4
import Proofs.Measure.MeasurableMeasureFilterEq6

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

theorem aux_sym_8997 : auxDef_14071 := by
  intro σ τ _ Z Z' π h f
  unfold aux_sym_10349 at h ⊢
  refine le_trans (AuxNs594.aux_le_lem_3747 fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))

theorem aux_lem_8833 : expDef_66 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := aux_le_lem_4699 (aux_sym_7730.map X) (aux_decl_805 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable_lem_45 hl) MeasurableSet.of_discrete,
      measureReal_def (aux_decl_805 _),
    AuxNs4295.exp_eq_zero_lem_12, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem aux_sym_10699 : auxDef_9610 := by
  intro σ _ Z Z' π h
  unfold aux_sym_10349 at h ⊢
  refine le_trans (AuxNs594.aux_le_lem_3747 fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem aux_lem_32965 : auxDef_7736 := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold aux_sym_10349 at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (AuxNs594.aux_le_lem_3747
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := aux_sym_7730) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem aux_sym_9749 : zmodDef_97 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end aux_sym_5167.E.aux_sym_384
