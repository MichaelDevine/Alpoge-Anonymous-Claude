module

public import Proofs.CoreArithmetic.ConvexMeasureNs2020ElementsCoreArithmeticLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs992Part2

@[expose] public section

open MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2020
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826

variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {Ω : Type*} [MeasurableSpace Ω]
  (C : ConvexMeasureNs992 Ω (M.Sub Unit))

theorem measurable_eq_lem_114 : ∃ e : Set Ω → M.toCoreArithmeticNs170.matrixLinearDef_1282, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.matrixLinearDef_58 (e E) ⊤ = C.cell E ∧ Sub.matrixLinearDef_58 (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  exact ⟨fun E => if hE : MeasurableSet E then
    (matrix_linear_eq_lem_374 (C.measurable_eq_lem_244 hE)).choose else 0,
    fun E hE => by simpa [hE] using (matrix_linear_eq_lem_374 (C.measurable_eq_lem_244 hE)).choose_spec⟩

theorem convex_measure_eq_of_measurable_lem_128 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have hK : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      C.cell G ≤ Sub.IsMatrixLinearIffPred130 (f - g) ⊥ := fun G hG h₁ h₂ => Sub.convex_measure_iff_lem.2 fun x hx => by
    simpa [Sub.matrix_linear_iff_lem_148, funext_iff, sub_eq_zero] using fun _ => h G hG h₁ h₂ x hx
  have hs : ∀ A, MeasurableSet A → (A ⊆ E ∨ A ⊆ Eᶜ) → C.cell A ≤ Sub.IsMatrixLinearIffPred130 (f - g) ⊥ := by
    intro A hA h_step_hyp_7626
    have h' : ∀ B ⊆ A, B ⊆ E ∨ B ⊆ Eᶜ := fun B hB => h_step_hyp_7626.imp hB.trans hB.trans
    rw [← Set.inter_union_compl A F, C.measurable_eq_fld_2 _ _ (hA.inter hF) (hA.inter hF.compl)]
    exact sup_le (hK _ (hA.inter hF) (h' _ Set.inter_subset_left) (.inl Set.inter_subset_right))
      (hK _ (hA.inter hF.compl) (h' _ Set.inter_subset_left) (.inr Set.inter_subset_right))
  have htop : (⊤ : M.Sub Unit) ≤ Sub.IsMatrixLinearIffPred130 (f - g) ⊥ := by
    rw [← (C.measurable_eq_lem_244 hE).sup_eq_top]
    exact sup_le (hs E hE (Or.inl le_rfl)) (hs _ hE.compl (Or.inr le_rfl))
  exact sub_eq_zero.1 (core_arithmetic_iff_lem_976.1 (le_bot_iff.1 ((Sub.submodule_eq_lem_330 _).le_iff_le.2 htop)))

section h_step_hyp_35964
variable {C} {e : Set Ω → M.toCoreArithmeticNs170.matrixLinearDef_1282} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.matrixLinearDef_58 (e E) ⊤ = C.cell E ∧ Sub.matrixLinearDef_58 (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem convex_measure_eq_of_measurable_lem_142 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ E) : (e E).1 (x ()) = x () := by
  exact core_arithmetic_eq_lem_3068 (he E hE).1
    ((he E hE).2.1 ▸ Sub.convex_measure_iff_lem.1 (C.convex_measure_le_of_measurable_lem_48 hG hE h.eventuallyLE) hx) ()

theorem convex_measure_eq_zero_of_measurable_lem (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ Eᶜ) : (e E).1 (x ()) = 0 := by
  exact core_arithmetic_eq_zero_lem_524 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2 ▸ Sub.convex_measure_iff_lem.1 (C.convex_measure_le_of_measurable_lem_48 hG hE.compl h.eventuallyLE) hx) ()

theorem measurable_eq_lem_198 : e Set.univ = 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := he Set.univ MeasurableSet.univ
  refine matrix_linear_eq_lem_4580 h₀ (one_mul 1) ?_ ?_
  · rw [h₁, C.prop_fld_1436, Sub.matrix_linear_eq_lem_11784]
  · rw [h₂, Set.compl_univ, C.measurable_le_lem_26, sub_self, Sub.matrix_linear_le_lem_1668]

theorem abs_eq_of_measurable_lem (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  have hEF := hE.inter hF
  refine convex_measure_eq_of_measurable_lem_128 C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  rcases h₂ with h₂ | h₂
  · rw [convex_measure_eq_of_measurable_lem_142 he hF hG hx h₂]
    rcases h₁ with h₁ | h₁
    · rw [convex_measure_eq_of_measurable_lem_142 he hEF hG hx (Set.subset_inter h₁ h₂), convex_measure_eq_of_measurable_lem_142 he hE hG hx h₁]
    · rw [convex_measure_eq_zero_of_measurable_lem he hEF hG hx (h₁.trans (Set.compl_subset_compl.2 Set.inter_subset_left)),
        convex_measure_eq_zero_of_measurable_lem he hE hG hx h₁]
  · rw [convex_measure_eq_zero_of_measurable_lem he hF hG hx h₂, map_zero,
      convex_measure_eq_zero_of_measurable_lem he hEF hG hx (h₂.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem abs_eq_of_measurable_disjoint_lem (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    e (E ∪ F) = e E + e F := by
  have hEF := hE.union hF
  refine convex_measure_eq_of_measurable_lem_128 C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  rcases h₁ with h₁ | h₁
  · rw [convex_measure_eq_of_measurable_lem_142 he hEF hG hx (h₁.trans Set.subset_union_left), convex_measure_eq_of_measurable_lem_142 he hE hG hx h₁,
      convex_measure_eq_zero_of_measurable_lem he hF hG hx (h₁.trans (Set.subset_compl_iff_disjoint_right.2 h)), add_zero]
  · rw [convex_measure_eq_zero_of_measurable_lem he hE hG hx h₁, zero_add]
    rcases h₂ with h₂ | h₂
    · rw [convex_measure_eq_of_measurable_lem_142 he hEF hG hx (h₂.trans Set.subset_union_right), convex_measure_eq_of_measurable_lem_142 he hF hG hx h₂]
    · rw [convex_measure_eq_zero_of_measurable_lem he hF hG hx h₂, convex_measure_eq_zero_of_measurable_lem he hEF hG hx
        (Set.compl_union E F ▸ Set.subset_inter h₁ h₂)]

theorem measurable_iff_lem_6 (S : M.Sub Unit) :
    C.ConvexMeasureShiftNs2 S ↔ ∀ E, MeasurableSet E → Sub.matrixLinearDef_58 (e E) S ≤ S := by
  exact forall₂_congr fun E hE => by rw [matrix_linear_iff_lem_518 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end h_step_hyp_35964

end PlacedTensorLiouville.ConvexMeasureNs2020
