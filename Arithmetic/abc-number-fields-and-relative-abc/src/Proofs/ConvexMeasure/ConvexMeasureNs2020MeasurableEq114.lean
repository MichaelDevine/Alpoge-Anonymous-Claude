module

public import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992

@[expose] public section

open MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2020
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826

variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : ConvexMeasureNs992 Ω (M.Sub Unit))

theorem measurable_eq_lem_114 : ∃ e : Set Ω → M.toCoreArithmeticNs170.matrixLinearDef_1282, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.matrixLinearDef_58 (e E) ⊤ = C.cell E ∧ Sub.matrixLinearDef_58 (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => matrix_linear_eq_lem_374 (C.measurable_eq_lem_244 hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem convex_measure_eq_of_measurable_lem_128 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ IsMatrixLinearIffPred130 (f - g) ⊥ :=
    fun G hG s t x hx => matrix_linear_iff_lem_148.2 (submodule_iff_lem_2.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have det_eq_lem_278 : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ IsMatrixLinearIffPred130 (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.measurable_eq_fld_2 _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← core_arithmetic_iff_lem_976, ← le_bot_iff, submodule_eq_lem_330, ← (C.measurable_eq_lem_244 hE).sup_eq_top]
  exact sup_le (det_eq_lem_278 E hE (.inl subset_rfl)) (det_eq_lem_278 _ hE.compl (.inr subset_rfl))

section h_step_hyp_35964
variable {C} {e : Set Ω → M.toCoreArithmeticNs170.matrixLinearDef_1282} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.matrixLinearDef_58 (e E) ⊤ = C.cell E ∧ Sub.matrixLinearDef_58 (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem convex_measure_eq_of_measurable_lem_142 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  core_arithmetic_eq_lem_3068 (he E hE).1 ((he E hE).2.1.ge (C.convex_measure_le_of_measurable_lem_48 hG hE h.eventuallyLE hx)) ()

theorem convex_measure_eq_zero_of_measurable_lem (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  core_arithmetic_eq_zero_lem_524 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.convex_measure_le_of_measurable_lem_48 hG hE.compl h.eventuallyLE hx)) ()

theorem measurable_eq_lem_198 : e Set.univ = 1 :=
  convex_measure_eq_of_measurable_lem_128 C .univ .univ fun G hG _ _ _ hx => convex_measure_eq_of_measurable_lem_142 he .univ hG hx G.subset_univ

theorem abs_eq_of_measurable_lem (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine convex_measure_eq_of_measurable_lem_128 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [convex_measure_eq_of_measurable_lem_142 he hF hG hx t]
    obtain s | s := s
    · rw [convex_measure_eq_of_measurable_lem_142 he hE hG hx s, convex_measure_eq_of_measurable_lem_142 he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [convex_measure_eq_zero_of_measurable_lem he hE hG hx s,
        convex_measure_eq_zero_of_measurable_lem he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [convex_measure_eq_zero_of_measurable_lem he hF hG hx t, map_zero,
      convex_measure_eq_zero_of_measurable_lem he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem abs_eq_of_measurable_disjoint_lem (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine convex_measure_eq_of_measurable_lem_128 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [convex_measure_eq_of_measurable_lem_142 he hE hG hx s, convex_measure_eq_zero_of_measurable_lem he hF hG hx (s.trans h.subset_compl_right), add_zero,
      convex_measure_eq_of_measurable_lem_142 he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [convex_measure_eq_zero_of_measurable_lem he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [convex_measure_eq_of_measurable_lem_142 he hF hG hx t, convex_measure_eq_of_measurable_lem_142 he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [convex_measure_eq_zero_of_measurable_lem he hF hG hx t, convex_measure_eq_zero_of_measurable_lem he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem measurable_iff_lem_6 (S : M.Sub Unit) : C.ConvexMeasureShiftNs2 S ↔ ∀ E, MeasurableSet E → Sub.matrixLinearDef_58 (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [matrix_linear_iff_lem_518 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end h_step_hyp_35964

end PlacedTensorLiouville.ConvexMeasureNs2020
