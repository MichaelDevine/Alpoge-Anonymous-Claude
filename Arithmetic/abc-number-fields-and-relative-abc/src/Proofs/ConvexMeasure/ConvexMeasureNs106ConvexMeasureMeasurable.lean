import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

theorem convex_measure_prop_of_measurable_lem_118 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem convex_measure_eq_lem_6532 {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_52} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (schemes_curves_eq_lem_2 Z) :=
  convex_measure_prop_of_measurable_lem_118 (measurable_abs_sum_ne_lem l)

theorem convex_measure_eq_lem_200 : ConvexMeasureStruct124 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := measurable_abs_sum_ne_lem h.1
  have h1 : schemes_curves_eq_lem_2 (Z ∘ e) = (schemes_curves_eq_lem_2 Z).map (fun x b => x (e b)) := by
    unfold schemes_curves_eq_lem_2
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => expDef_50 ((z ∘ e) b)) =
      (Measure.pi fun α => expDef_50 (z α)).map (fun x b => x (e b)) :=
    (convex_measure_eq_lem_1242 (fun α => expDef_50 (z α)) e).symm
  rw [h1, h2]
  have := convex_measure_eq_lem_6532 h.1
  exact (discr_measurable_le_lem _ _ _).trans h.2

theorem convex_measure_eq_lem_3756 : ConvexMeasureStruct38 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := measurable_abs_sum_ne_lem h.1
  have h1 : CoreArithmeticInjNs2.map (Z α) = (schemes_curves_eq_lem_2 Z).map (fun x => x α) := by
    unfold schemes_curves_eq_lem_2
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : expDef_50 (z α) = (Measure.pi fun α => expDef_50 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => expDef_50 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := convex_measure_eq_lem_6532 h.1
  exact (discr_measurable_le_lem _ _ _).trans h.2

theorem convex_measure_eq_lem_2830 : ConvexMeasureStruct86 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).convex_measure_eq_lem_1760 g, ?_⟩
  have e : schemes_curves_eq_lem_2 (convexMeasureDef_90 g Z) = schemes_curves_eq_lem_2 Z := by
    have h' := Measure.map_map (μ := CoreArithmeticInjNs2) (measurable_abs_sum_ne_lem h.1) (measurable_eq_lem_66 g⁻¹)
    rw [convex_measure_mem_lem_222] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem convex_measure_eq_lem_6360 : ConvexMeasureStruct6 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := convex_measure_eq_lem_6532 h.1
  have := convex_measure_eq_lem_6532 l'
  have h1 : absMeasurableDef (schemes_curves_eq_lem_2 Z') (schemes_curves_eq_lem_2 Z) ≤ π' := by
    refine (abs_ne_lem_38 (MatrixLinearNs370.Loc.coreArithmeticDef_34 l') (MatrixLinearNs370.Loc.coreArithmeticDef_34 h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := convex_measure_le_lem_2026 (schemes_curves_eq_lem_2 Z') (schemes_curves_eq_lem_2 Z) (Measure.pi fun α => expDef_50 (z α))
  linarith [h.2]

end Arithmetic2.E.ConvexMeasureNs106
