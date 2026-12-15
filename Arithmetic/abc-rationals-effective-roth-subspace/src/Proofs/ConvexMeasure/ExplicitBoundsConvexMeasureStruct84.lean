import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasure228
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
import Proofs.ConvexMeasure.CombinatoricsGraphNs786ExpZmodEventually

open MeasureTheory
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights

def ConvexMeasureStruct84 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_228) (I : Finset CombinatoricsGraphNs16)
  (π : ℝ), (∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) → (∀ α, DependsOn (Z' α) (I : Set CombinatoricsGraphNs16)) →
  absMeasurableDef (convexMeasureDef_236 Z) (convexMeasureDef_236 Z') ≤ π →
  ∃ g : SchemesCurvesNs400, Renaming g.1 I ∧ IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) Z' π

def ConvexMeasureStruct32 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_228) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → absMeasurableDef (convexMeasureDef_236 Z) (convexMeasureDef_236 Z') ≤ π →
  ∃ g : SchemesCurvesNs400, IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) Z' π

def IsConvexMeasureExistsPred72 : Prop := ∀ (X : convexMeasureDef_228) (x π : ℝ), NormAbsStruct X x π → 0 ≤ x →
  ∃ g : SchemesCurvesNs400, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g (MatrixLinearNs370.expDef x 0) ω ≠ X ω) ≤ π

def AbsStruct30 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_228)
  (z : σ → ℝ) (π π' : ℝ), IsConvexMeasureLePred44 Z z π → IsConvexMeasureLePred44 Z' z π' →
  ∃ g : SchemesCurvesNs400, IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) Z' (π + π')

private theorem convex_measure_prop_of_abs_lem_12 {σ : Type} (g : SchemesCurvesNs400) (Z Z' : σ → convexMeasureDef_228) (π : ℝ)
    (h : CoreArithmeticInjNs2.real {ω | convex_measure_eq_lem_1760 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) Z' π := by
  unfold IsConvexMeasureExistsPred96 card_abs_prod_le_lem
  refine le_of_eq_of_le (congrArg CoreArithmeticInjNs2.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance convex_measure_prop_lem_152 {σ : Type} (Z : σ → convexMeasureDef_228) :
    IsProbabilityMeasure (convexMeasureDef_236 Z) := by
  unfold convexMeasureDef_236
  infer_instance

theorem convex_measure_eq_lem_1380 : ConvexMeasureStruct84 := by
  intro σ _ Z Z' I π IsConvexMeasureExistsPred82 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set CombinatoricsGraphNs16) := fun _ _ e => funext fun α => IsConvexMeasureExistsPred82 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set CombinatoricsGraphNs16) := fun _ _ e => funext fun α => hZ' α e
  have m := measurable_eq_lem_70 ⟨I, d⟩
  have m' := measurable_eq_lem_70 ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := MatrixLinearNs370.combinatorics_graph_ne_lem_72 d d' (ε := π) fun A => by
    have := abs_le_lem_1066 (convexMeasureDef_236 Z) (convexMeasureDef_236 Z') A
    rw [convexMeasureDef_236, convexMeasureDef_236, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, convex_measure_prop_of_abs_lem_12 g Z Z' π hoff⟩

theorem convex_measure_eq_lem_3690 : ConvexMeasureStruct32 := by
  intro σ _ Z Z' π IsConvexMeasureExistsPred82 hZ' hπ
  obtain ⟨g, hg⟩ := abs_ne_of_measurable_lem (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82) (MatrixLinearNs370.Loc.coreArithmeticDef_34 hZ')
  exact ⟨g, convex_measure_prop_of_abs_lem_12 g Z Z' π (hg.trans hπ)⟩

theorem convex_measure_eq_lem_4868 : IsConvexMeasureExistsPred72 := by
  intro X x π hX hx
  have convexMeasureDef_642 := CombinatoricsGraphNs786.exp_zmod_eventually_lem x
  obtain ⟨g, hg⟩ := abs_ne_of_measurable_lem convexMeasureDef_642 hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (convex_measure_le_lem_2026 _ (expDef_50 x) _).trans ?_
  rw [convex_measure_eq_zero_lem_282 (expDef_50 x)]
  linarith [CombinatoricsGraphNs786.convex_measure_le_lem_3542 hx, hX.2]

theorem convex_measure_eq_lem_3284 : AbsStruct30 := by
  intro σ _ Z Z' z π π' IsConvexMeasureExistsPred82 hZ'
  refine convex_measure_eq_lem_3690 Z Z' (π + π') IsConvexMeasureExistsPred82.1 hZ'.1 ?_
  refine (convex_measure_le_lem_2026 _ (Measure.pi fun α => expDef_50 (z α)) _).trans ?_
  rw [convex_measure_eq_zero_lem_282 (Measure.pi fun α => expDef_50 (z α))]
  exact add_le_add IsConvexMeasureExistsPred82.2 hZ'.2

end ExplicitBounds
