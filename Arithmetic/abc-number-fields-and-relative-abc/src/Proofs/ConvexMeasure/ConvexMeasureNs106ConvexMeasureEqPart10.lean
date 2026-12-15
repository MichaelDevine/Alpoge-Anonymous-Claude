import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEq

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

theorem convex_measure_eq_lem_6200 : ConvexMeasureStruct140 := by
  intro σ τ _ Z Z' π h f
  unfold MatrixLinearNs2764 at h ⊢
  refine le_trans (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))

theorem convex_measure_eq_lem_2048 : IsExpAbsLePred4 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := abs_le_lem_1066 (CoreArithmeticInjNs2.map X) (expDef_50 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable_eq_lem_70 hl) MeasurableSet.of_discrete,
      measureReal_def (expDef_50 _),
    ConvexMeasurePiNs.exp_abs_eq_zero_lem_6, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem convex_measure_eq_lem_7494 : ConvexMeasureStruct108 := by
  intro σ _ Z Z' π h
  unfold MatrixLinearNs2764 at h ⊢
  refine le_trans (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem convex_measure_eq_lem_7602 : ConvexMeasureStruct92 := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold MatrixLinearNs2764 at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (ConvexMeasureIndexNs.convex_measure_iff_lem_124
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := CoreArithmeticInjNs2) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem convex_measure_eq_lem_6766 : ZmodStruct18 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end Arithmetic2.E.ConvexMeasureNs106
