import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2
import Proofs.ConvexMeasure.ConvexMeasureNs106ConvexMeasureMeasurable
import Proofs.ConvexMeasure.CombinatoricsGraphNs786ExpZmodEventually

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

private theorem convex_measure_iff_lem_318 {σ : Type} (g : SchemesCurvesNs400) (Z Z' : σ → convexMeasureDef_52) (ω : towerBound) :
    (convex_measure_eq_lem_1760 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, convexMeasureDef_90 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem convex_measure_prop_of_abs_lem_22 {σ : Type} [Fintype σ] (g : SchemesCurvesNs400) (Z Z' : σ → convexMeasureDef_52) (π : ℝ)
    (h : CoreArithmeticInjNs2.real {ω | convex_measure_eq_lem_1760 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : MatrixLinearNs2764 (convexMeasureDef_90 g Z) Z' π := by
  unfold MatrixLinearNs2764 card_abs_prod_le_lem
  have e : {ω | ∃ α, convexMeasureDef_90 g Z α ω ≠ Z' α ω} = {ω | convex_measure_eq_lem_1760 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (convex_measure_iff_lem_318 g Z Z' ω).symm
  rw [e]
  exact h

theorem convex_measure_eq_lem_1622 : ConvexMeasureStruct118 := by
  intro σ _ Z Z' I π IsConvexMeasureExistsPred82 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set CombinatoricsGraphNs16) := fun ω ω' e => funext fun α => IsConvexMeasureExistsPred82 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set CombinatoricsGraphNs16) := fun ω ω' e => funext fun α => hZ' α e
  have m := measurable_eq_lem_70 (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := measurable_eq_lem_70 (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (schemes_curves_eq_lem_2 Z) := convex_measure_prop_of_measurable_lem_118 m
  haveI : IsProbabilityMeasure (schemes_curves_eq_lem_2 Z') := convex_measure_prop_of_measurable_lem_118 m'
  obtain ⟨g, hg, hoff⟩ := MatrixLinearNs370.combinatorics_graph_ne_lem_72 d d' (ε := π) fun A => by
    have := abs_le_lem_1066 (schemes_curves_eq_lem_2 Z) (schemes_curves_eq_lem_2 Z') A
    unfold schemes_curves_eq_lem_2 at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, convex_measure_prop_of_abs_lem_22 g Z Z' π hoff⟩

theorem convex_measure_eq_lem_5528 : ConvexMeasureStruct80 := by
  intro σ _ Z Z' π IsConvexMeasureExistsPred82 hZ' hπ
  obtain ⟨g, hg⟩ := abs_ne_of_measurable_lem (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82) (MatrixLinearNs370.Loc.coreArithmeticDef_34 hZ')
  exact ⟨g, convex_measure_prop_of_abs_lem_22 g Z Z' π (hg.trans hπ)⟩

theorem convex_measure_eq_lem_704 : ConvexMeasureStruct110 := by
  intro σ _ Z Z' z π π' IsConvexMeasureExistsPred82 hZ'
  have m := measurable_eq_lem_70 (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82.1)
  have m' := measurable_eq_lem_70 (MatrixLinearNs370.Loc.coreArithmeticDef_34 hZ'.1)
  haveI : IsProbabilityMeasure (schemes_curves_eq_lem_2 Z) := convex_measure_prop_of_measurable_lem_118 m
  haveI : IsProbabilityMeasure (schemes_curves_eq_lem_2 Z') := convex_measure_prop_of_measurable_lem_118 m'
  have ht : absMeasurableDef (schemes_curves_eq_lem_2 Z) (schemes_curves_eq_lem_2 Z') ≤ π + π' := by
    refine (convex_measure_le_lem_2026 (schemes_curves_eq_lem_2 Z) (Measure.pi fun α => expDef_50 (z α)) (schemes_curves_eq_lem_2 Z')).trans ?_
    rw [convex_measure_eq_zero_lem_282 (Measure.pi fun α => expDef_50 (z α)) (schemes_curves_eq_lem_2 Z')]
    exact add_le_add IsConvexMeasureExistsPred82.2 hZ'.2
  exact convex_measure_eq_lem_5528 Z Z' (π + π') IsConvexMeasureExistsPred82.1 hZ'.1 ht

theorem convex_measure_eq_lem_6182 : IsConvexMeasureExistsPred130 := by
  intro X x π hX hx
  have convexMeasureDef_642 := CombinatoricsGraphNs786.exp_zmod_eventually_lem x
  have m0 := measurable_eq_lem_70 convexMeasureDef_642
  have mvpolyPolyProdDef_8 := measurable_eq_lem_70 hX.1
  haveI : IsProbabilityMeasure (CoreArithmeticInjNs2.map (MatrixLinearNs370.expDef x 0)) :=
      convex_measure_prop_of_measurable_lem_118 m0
  haveI : IsProbabilityMeasure (CoreArithmeticInjNs2.map X) := convex_measure_prop_of_measurable_lem_118 mvpolyPolyProdDef_8
  obtain ⟨g, hg⟩ := abs_ne_of_measurable_lem convexMeasureDef_642 hX.1
  refine ⟨g, ?_⟩
  have ht : absMeasurableDef (CoreArithmeticInjNs2.map (MatrixLinearNs370.expDef x 0)) (CoreArithmeticInjNs2.map X) ≤ π := by
    refine (convex_measure_le_lem_2026 _ (expDef_50 x) _).trans ?_
    rw [convex_measure_eq_zero_lem_282 (expDef_50 x) (CoreArithmeticInjNs2.map X)]
    linarith [CombinatoricsGraphNs786.convex_measure_le_lem_3542 hx, hX.2]
  exact hg.trans ht

end Arithmetic2.E.ConvexMeasureNs106
