import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasure228
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEq
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights

def ConvexMeasureStruct20 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → convexMeasureDef_228)
  (z : σ → ℝ) (π : ℝ), IsConvexMeasureLePred44 Z z π → ∀ e : τ ↪ σ, IsConvexMeasureLePred44 (Z ∘ e) (z ∘ e) π

def ConvexMeasureStruct8 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_228)
  (z : σ → ℝ) (π : ℝ), IsConvexMeasureLePred44 Z z π → ∀ α, NormAbsStruct (Z α) (z α) π

def ConvexMeasureStruct34 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_228)
  (z : σ → ℝ) (π : ℝ), IsConvexMeasureLePred44 Z z π → ∀ g : SchemesCurvesNs400, IsConvexMeasureLePred44 (convexMeasureDef_894 g Z) z π

def ConvexMeasureStruct106 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_228)
  (z : σ → ℝ) (π π' : ℝ), IsConvexMeasureLePred44 Z z π → (∀ α, Loc (Z' α)) → IsConvexMeasureExistsPred96 Z Z' π' →
  IsConvexMeasureLePred44 Z' z (π + π')

def ConvexMeasureStruct10 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_228) (π : ℝ),
  IsConvexMeasureExistsPred96 Z Z' π → ∀ f : τ → (σ → ℤ) → ℤ,
  IsConvexMeasureExistsPred96 (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def IsExpAbsLePred2 : Prop := ∀ (X : convexMeasureDef_228) (x π : ℝ), NormAbsStruct X x π →
  card_abs_prod_le_lem (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def ConvexMeasureStruct28 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_228) (π : ℝ),
  IsConvexMeasureExistsPred96 Z Z' π → IsConvexMeasureExistsPred96 Z' Z π

def ConvexMeasureStruct68 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → convexMeasureDef_228) (π π' : ℝ),
  IsConvexMeasureExistsPred96 Z Z' π → IsConvexMeasureExistsPred96 Z' Z'' π' → IsConvexMeasureExistsPred96 Z Z'' (π + π')

def ZmodStruct18 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → convexMeasureDef_228) (E : σ → towerBound → ZMod q) (p p' : ℝ), ConvexMeasureNs634 q Z E p → p ≤ p' → ConvexMeasureNs634 q Z E p'

def ConvexMeasureStruct56 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → convexMeasureDef_228) (π : ℝ)
  (g : SchemesCurvesNs400), (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → IsConvexMeasureExistsPred96 Z Z' π →
  IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) (convexMeasureDef_894 g Z') π

def ConvexMeasureStruct98 : Prop := ∀ {σ : Type} (g g' : SchemesCurvesNs400) (Z : σ → convexMeasureDef_228),
  convexMeasureDef_894 (g * g') Z = convexMeasureDef_894 g (convexMeasureDef_894 g' Z)

def ConvexMeasureStruct62 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → convexMeasureDef_228) (z : σ → ℝ)
  (π π' : ℝ), IsConvexMeasureLePred44 Z z π → π ≤ π' → IsConvexMeasureLePred44 Z z π'

private theorem convex_measure_prop_lem_152 {σ : Type} [Finite σ] {Z : σ → convexMeasureDef_228}
    (l : ∀ α, Loc (Z α)) : IsProbabilityMeasure (convexMeasureDef_236 Z) :=
  have := Fintype.ofFinite σ
  (Measure.isProbabilityMeasure_map_iff (measurable_abs_sum_ne_lem l).aemeasurable).2 inferInstance

private def convexMeasureDef_434 (g : SchemesCurvesNs400) : towerBound ≃ᵐ towerBound where
  toEquiv := g.1.symm
  measurable_toFun := measurable_eq_lem_66 g⁻¹
  measurable_invFun := measurable_eq_lem_66 g

theorem convex_measure_eq_lem_3044 : ConvexMeasureStruct20 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have := convex_measure_prop_lem_152 h.1
  have h1 : convexMeasureDef_236 (Z ∘ e) = (convexMeasureDef_236 Z).map fun x b => x (e b) := by
    rw [convexMeasureDef_236, convexMeasureDef_236, Measure.map_map Measurable.of_discrete (measurable_abs_sum_ne_lem h.1)]
    rfl
  rw [h1, show (Measure.pi fun b => expDef_50 ((z ∘ e) b)) = _ from
    (convex_measure_eq_lem_1242 (fun α => expDef_50 (z α)) e).symm]
  exact (discr_measurable_le_lem _ _ _).trans h.2

theorem convex_measure_eq_lem_4876 : ConvexMeasureStruct8 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have := convex_measure_prop_lem_152 h.1
  have h1 : CoreArithmeticInjNs2.map (Z α) = (convexMeasureDef_236 Z).map fun x => x α := by
    rw [convexMeasureDef_236, Measure.map_map Measurable.of_discrete (measurable_abs_sum_ne_lem h.1)]
    rfl
  rw [h1, ← (measurePreserving_eval (fun α => expDef_50 (z α)) α).map_eq]
  exact (discr_measurable_le_lem _ _ _).trans h.2

theorem convex_measure_eq_lem_5084 : ConvexMeasureStruct34 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).convex_measure_eq_lem_1760 g, ?_⟩
  have e : convexMeasureDef_236 (convexMeasureDef_894 g Z) = convexMeasureDef_236 Z := by
    have h' := Measure.map_map (μ := CoreArithmeticInjNs2) (measurable_abs_sum_ne_lem h.1) (measurable_eq_lem_66 g⁻¹)
    rw [convex_measure_mem_lem_222] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem convex_measure_eq_lem_7402 : ConvexMeasureStruct106 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := convex_measure_prop_lem_152 h.1
  have := convex_measure_prop_lem_152 l'
  have h1 : absMeasurableDef (convexMeasureDef_236 Z') (convexMeasureDef_236 Z) ≤ π' := by
    refine (abs_ne_lem_38 (MatrixLinearNs370.Loc.coreArithmeticDef_34 l') (MatrixLinearNs370.Loc.coreArithmeticDef_34 h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  linarith [h.2, convex_measure_le_lem_2026 (convexMeasureDef_236 Z') (convexMeasureDef_236 Z) (Measure.pi fun α => expDef_50 (z α))]

theorem convex_measure_eq_lem_3636 : ConvexMeasureStruct10 := by
  intro σ τ _ Z Z' π h f
  refine le_trans (measureReal_mono fun ω ⟨β, hβ⟩ => ?_) h
  by_contra hc
  exact hβ (congrArg (f β) (funext fun α => not_not.1 fun hα => hc ⟨α, hα⟩))

theorem convex_measure_eq_lem_1838 : IsExpAbsLePred2 := by
  intro X x π ⟨hl, ht⟩
  have key := abs_le_lem_1066 (CoreArithmeticInjNs2.map X) (expDef_50 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (measurable_eq_lem_70 hl) MeasurableSet.of_discrete,
    measureReal_def (expDef_50 _), ConvexMeasurePiNs.exp_abs_eq_zero_lem_6, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem convex_measure_eq_lem_7264 : ConvexMeasureStruct28 := by
  intro σ _ Z Z' π h
  refine le_trans (measureReal_mono fun ω ⟨α, hα⟩ => ?_) h
  exact ⟨α, Ne.symm hα⟩

theorem convex_measure_exists_lem_286 : ConvexMeasureStruct68 := by
  intro σ _ Z Z' Z'' π π' h h'
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (measureReal_mono fun ω (hω : ∃ α, Z α ω ≠ Z'' α ω) => ?_)
    (measureReal_union_le (μ := CoreArithmeticInjNs2) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω})
  obtain ⟨α, hα⟩ := hω
  by_cases h1 : Z α ω = Z' α ω
  · exact Or.inr ⟨α, h1 ▸ hα⟩
  · exact Or.inl ⟨α, h1⟩

theorem convex_measure_eq_lem_4940 : ZmodStruct18 := fun _ _ _ _ _ _ h hp => ⟨h.1, h.2.trans hp⟩

theorem convex_measure_eq_lem_4000 : ConvexMeasureStruct56 := by
  intro σ _ Z Z' π g _ _ h
  have hP : CoreArithmeticInjNs2.map (convexMeasureDef_434 g) = CoreArithmeticInjNs2 := convex_measure_mem_lem_222 g⁻¹
  refine le_of_eq_of_le ?_ h
  change CoreArithmeticInjNs2.real (convexMeasureDef_434 g ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) = _
  rw [measureReal_def, ← (convexMeasureDef_434 g).map_apply, hP]
  rfl

theorem convex_measure_eq_lem_1642 : ConvexMeasureStruct98 := fun _ _ _ => rfl

theorem convex_measure_eq_lem_2366 : ConvexMeasureStruct62 :=
  fun _ _ _ _ h le => ⟨h.1, h.2.trans le⟩

end ExplicitBounds
