module

public import Proofs.LinearMap.LinearMapTendstoNhdsLe
public import Proofs.Measure.MeasurableMeasureIntegralDefs2

@[expose] public section

open MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs6302
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_3844

variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {Ω : Type*} [MeasurableSpace Ω] (C : AuxNs3234 Ω (M.Sub Unit))

theorem measurable_eq_lem : ∃ e : Set Ω → M.toAuxStruct26.subalgebraDef_25, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.linearMapDef_4 (e E) ⊤ = C.cell E ∧ Sub.linearMapDef_4 (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  choose e he using fun E (hE : MeasurableSet E) => aux_eq_lem_443 (C.of_measurable_lem_54 hE)
  exact ⟨fun E => if hE : MeasurableSet E then e E hE else 0, fun E hE => by simpa only [hE, dite_true] using he E hE⟩

theorem eq_of_measurable_lem_19 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) {f g : M.toAuxStruct26.subalgebraDef_25}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have part : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) → C.cell G ≤ linearMapComapDef_2 (f - g) ⊥ :=
    fun G hG s t x hx => aux_iff_lem_262.2 (aux_sym_334.2 (funext fun _ => sub_eq_zero.2 (h G hG s t x hx)))
  have aux_sym_8482 : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → C.cell G ≤ linearMapComapDef_2 (f - g) ⊥ := fun G hG s => by
    rw [← Set.inter_union_compl G F, C.measurable_fld_5 _ _ (hG.inter hF) (hG.inter hF.compl)]
    exact sup_le (part _ (hG.inter hF) (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans)
      (.inl Set.inter_subset_right)) (part _ (hG.inter hF.compl)
      (s.imp Set.inter_subset_left.trans Set.inter_subset_left.trans) (.inr Set.inter_subset_right))
  rw [← sub_eq_zero, ← aux_iff_lem_1954, ← le_bot_iff, aux_lem_23800, ← (C.of_measurable_lem_54 hE).sup_eq_top]
  exact sup_le (aux_sym_8482 E hE (.inl subset_rfl)) (aux_sym_8482 _ hE.compl (.inr subset_rfl))

section h_step_31728
variable {C} {e : Set Ω → M.toAuxStruct26.subalgebraDef_25} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.linearMapDef_4 (e E) ⊤ = C.cell E ∧ Sub.linearMapDef_4 (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem eq_of_measurable_lem_24 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ E) :
    (e E).1 (x ()) = x () :=
  aux_eq_lem_2101 (he E hE).1 ((he E hE).2.1.ge (C.aux_le_lem_9417 hG hE h.eventuallyLE hx)) ()

theorem eq_zero_of_measurable_lem_2 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1) (h : G ⊆ Eᶜ) :
    (e E).1 (x ()) = 0 :=
  aux_eq_zero_lem_1082 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2.ge (C.aux_le_lem_9417 hG hE.compl h.eventuallyLE hx)) ()

theorem aux_eq_lem_12648 : e Set.univ = 1 :=
  eq_of_measurable_lem_19 C .univ .univ fun G hG _ _ _ hx => eq_of_measurable_lem_24 he .univ hG hx G.subset_univ

theorem eq_of_measurable_lem_4 (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  refine eq_of_measurable_lem_19 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  obtain t | t := t
  · rw [eq_of_measurable_lem_24 he hF hG hx t]
    obtain s | s := s
    · rw [eq_of_measurable_lem_24 he hE hG hx s, eq_of_measurable_lem_24 he (hE.inter hF) hG hx (Set.subset_inter s t)]
    · rw [eq_zero_of_measurable_lem_2 he hE hG hx s,
        eq_zero_of_measurable_lem_2 he (hE.inter hF) hG hx (s.trans (Set.compl_subset_compl.2 Set.inter_subset_left))]
  · rw [eq_zero_of_measurable_lem_2 he hF hG hx t, map_zero,
      eq_zero_of_measurable_lem_2 he (hE.inter hF) hG hx (t.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem eq_of_measurable_lem_27 (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) : e (E ∪ F) = e E + e F := by
  refine eq_of_measurable_lem_19 C hE hF fun G hG s t x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  obtain s | s := s
  · rw [eq_of_measurable_lem_24 he hE hG hx s, eq_zero_of_measurable_lem_2 he hF hG hx (s.trans h.subset_compl_right), add_zero,
      eq_of_measurable_lem_24 he (hE.union hF) hG hx (s.trans Set.subset_union_left)]
  · rw [eq_zero_of_measurable_lem_2 he hE hG hx s, zero_add]
    obtain t | t := t
    · rw [eq_of_measurable_lem_24 he hF hG hx t, eq_of_measurable_lem_24 he (hE.union hF) hG hx (t.trans Set.subset_union_right)]
    · rw [eq_zero_of_measurable_lem_2 he hF hG hx t, eq_zero_of_measurable_lem_2 he (hE.union hF) hG hx (Set.compl_union E F ▸ Set.subset_inter s t)]

theorem measurable_iff_lem_2 (S : M.Sub Unit) : C.AuxNs6352 S ↔ ∀ E, MeasurableSet E → Sub.linearMapDef_4 (e E) S ≤ S :=
  forall₂_congr fun E hE => by rw [aux_iff_lem_872 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end h_step_31728

end aux_sym_4249.AuxNs6302
