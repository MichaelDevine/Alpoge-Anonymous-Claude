module

public import Proofs.LinearMap.LinearMapTendstoNhdsLe2
public import Proofs.Measure.MeasurableMeasureIntegrableDefs5

@[expose] public section

open MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs6302
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_3844

variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {Ω : Type*} [MeasurableSpace Ω]
  (C : AuxNs3234 Ω (M.Sub Unit))

theorem measurable_eq_lem : ∃ e : Set Ω → M.toAuxStruct26.subalgebraDef_25, ∀ E, MeasurableSet E →
    e E * e E = e E ∧ Sub.linearMapDef_4 (e E) ⊤ = C.cell E ∧ Sub.linearMapDef_4 (1 - e E) ⊤ = C.cell Eᶜ := by
  classical
  exact ⟨fun E => if hE : MeasurableSet E then
    (aux_eq_lem_443 (C.of_measurable_lem_54 hE)).choose else 0,
    fun E hE => by simpa [hE] using (aux_eq_lem_443 (C.of_measurable_lem_54 hE)).choose_spec⟩

theorem eq_of_measurable_lem_19 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    {f g : M.toAuxStruct26.subalgebraDef_25}
    (h : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      ∀ x ∈ (C.cell G).1, f.1 (x ()) = g.1 (x ())) : f = g := by
  have hK : ∀ G, MeasurableSet G → (G ⊆ E ∨ G ⊆ Eᶜ) → (G ⊆ F ∨ G ⊆ Fᶜ) →
      C.cell G ≤ Sub.linearMapComapDef_2 (f - g) ⊥ := fun G hG h₁ h₂ => Sub.aux_iff_lem_16.2 fun x hx => by
    simpa [Sub.aux_iff_lem_262, funext_iff, sub_eq_zero] using fun _ => h G hG h₁ h₂ x hx
  have hs : ∀ A, MeasurableSet A → (A ⊆ E ∨ A ⊆ Eᶜ) → C.cell A ≤ Sub.linearMapComapDef_2 (f - g) ⊥ := by
    intro A hA h_step_6701
    have h' : ∀ B ⊆ A, B ⊆ E ∨ B ⊆ Eᶜ := fun B hB => h_step_6701.imp hB.trans hB.trans
    rw [← Set.inter_union_compl A F, C.measurable_fld_5 _ _ (hA.inter hF) (hA.inter hF.compl)]
    exact sup_le (hK _ (hA.inter hF) (h' _ Set.inter_subset_left) (.inl Set.inter_subset_right))
      (hK _ (hA.inter hF.compl) (h' _ Set.inter_subset_left) (.inr Set.inter_subset_right))
  have htop : (⊤ : M.Sub Unit) ≤ Sub.linearMapComapDef_2 (f - g) ⊥ := by
    rw [← (C.of_measurable_lem_54 hE).sup_eq_top]
    exact sup_le (hs E hE (Or.inl le_rfl)) (hs _ hE.compl (Or.inr le_rfl))
  exact sub_eq_zero.1 (aux_iff_lem_1954.1 (le_bot_iff.1 ((Sub.aux_lem_23800 _).le_iff_le.2 htop)))

section h_step_31728
variable {C} {e : Set Ω → M.toAuxStruct26.subalgebraDef_25} (he : ∀ E, MeasurableSet E →
  e E * e E = e E ∧ Sub.linearMapDef_4 (e E) ⊤ = C.cell E ∧ Sub.linearMapDef_4 (1 - e E) ⊤ = C.cell Eᶜ)
  {E F G : Set Ω} {x : Unit → M.W}
include he

theorem eq_of_measurable_lem_24 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ E) : (e E).1 (x ()) = x () := by
  exact aux_eq_lem_2101 (he E hE).1
    ((he E hE).2.1 ▸ Sub.aux_iff_lem_16.1 (C.aux_le_lem_9417 hG hE h.eventuallyLE) hx) ()

theorem eq_zero_of_measurable_lem_2 (hE : MeasurableSet E) (hG : MeasurableSet G) (hx : x ∈ (C.cell G).1)
    (h : G ⊆ Eᶜ) : (e E).1 (x ()) = 0 := by
  exact aux_eq_zero_lem_1082 (by rw [mul_sub, mul_one, (he E hE).1, sub_self])
    ((he E hE).2.2 ▸ Sub.aux_iff_lem_16.1 (C.aux_le_lem_9417 hG hE.compl h.eventuallyLE) hx) ()

theorem aux_eq_lem_12648 : e Set.univ = 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := he Set.univ MeasurableSet.univ
  refine aux_eq_lem_5428 h₀ (one_mul 1) ?_ ?_
  · rw [h₁, C.fld_1812, Sub.aux_eq_lem_13938]
  · rw [h₂, Set.compl_univ, C.aux_eq_lem_8136, sub_self, Sub.aux_sym_7480]

theorem eq_of_measurable_lem_4 (hE : MeasurableSet E) (hF : MeasurableSet F) : e (E ∩ F) = e E * e F := by
  have hEF := hE.inter hF
  refine eq_of_measurable_lem_19 C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 ((e F).1 (x ()))
  rcases h₂ with h₂ | h₂
  · rw [eq_of_measurable_lem_24 he hF hG hx h₂]
    rcases h₁ with h₁ | h₁
    · rw [eq_of_measurable_lem_24 he hEF hG hx (Set.subset_inter h₁ h₂), eq_of_measurable_lem_24 he hE hG hx h₁]
    · rw [eq_zero_of_measurable_lem_2 he hEF hG hx (h₁.trans (Set.compl_subset_compl.2 Set.inter_subset_left)),
        eq_zero_of_measurable_lem_2 he hE hG hx h₁]
  · rw [eq_zero_of_measurable_lem_2 he hF hG hx h₂, map_zero,
      eq_zero_of_measurable_lem_2 he hEF hG hx (h₂.trans (Set.compl_subset_compl.2 Set.inter_subset_right))]

theorem eq_of_measurable_lem_27 (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    e (E ∪ F) = e E + e F := by
  have hEF := hE.union hF
  refine eq_of_measurable_lem_19 C hE hF fun G hG h₁ h₂ x hx => ?_
  change _ = (e E).1 (x ()) + (e F).1 (x ())
  rcases h₁ with h₁ | h₁
  · rw [eq_of_measurable_lem_24 he hEF hG hx (h₁.trans Set.subset_union_left), eq_of_measurable_lem_24 he hE hG hx h₁,
      eq_zero_of_measurable_lem_2 he hF hG hx (h₁.trans (Set.subset_compl_iff_disjoint_right.2 h)), add_zero]
  · rw [eq_zero_of_measurable_lem_2 he hE hG hx h₁, zero_add]
    rcases h₂ with h₂ | h₂
    · rw [eq_of_measurable_lem_24 he hEF hG hx (h₂.trans Set.subset_union_right), eq_of_measurable_lem_24 he hF hG hx h₂]
    · rw [eq_zero_of_measurable_lem_2 he hF hG hx h₂, eq_zero_of_measurable_lem_2 he hEF hG hx
        (Set.compl_union E F ▸ Set.subset_inter h₁ h₂)]

theorem measurable_iff_lem_2 (S : M.Sub Unit) :
    C.AuxNs6352 S ↔ ∀ E, MeasurableSet E → Sub.linearMapDef_4 (e E) S ≤ S := by
  exact forall₂_congr fun E hE => by rw [aux_iff_lem_872 (he E hE).1, (he E hE).2.1, (he E hE).2.2]
end h_step_31728

end aux_sym_4249.AuxNs6302
