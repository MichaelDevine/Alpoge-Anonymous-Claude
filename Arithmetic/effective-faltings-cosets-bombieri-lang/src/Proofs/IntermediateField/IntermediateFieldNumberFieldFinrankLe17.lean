module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank22

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Module

private lemma finrank_le_of_intermediate_field_number_field_lem_3 (F : Type) [Field F] [NumberField F]
    (K : IntermediateField ℚ F) : FiniteDimensional ℚ K ∧ finrank ℚ K ≤ finrank ℚ F :=
  ⟨inferInstance, LinearMap.finrank_le_finrank_of_injective
    (f := (IntermediateField.val K).toLinearMap) Subtype.val_injective⟩

private lemma of_intermediate_field_number_field_lem {F : Type} [Field F] [NumberField F]
    {K : IntermediateField ℚ F} {z : K} (hz : IsOfFinOrder z) : IsOfFinOrder (z : F) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hz ⊢
  obtain ⟨m, hm, h_step_9658⟩ := hz
  exact ⟨m, hm, by rw [← IntermediateField.coe_pow, h_step_9658, IntermediateField.coe_one]⟩

theorem aux_lem_13222 : auxDef_2646 := by
  intro C hH hC d F _ _ hF a b x y ha hb n hn heq
  set K := IntermediateField.adjoin ℚ ({a, b, x, y} : Set F)
  obtain ⟨hfin, hle⟩ := finrank_le_of_intermediate_field_number_field_lem_3 F K
  have : NumberField K := ⟨⟩
  set a' : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set b' : K := ⟨b, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set x' : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set y' : K := ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hgen : IntermediateField.adjoin ℚ ({a', b', x', y'} : Set K) = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    simp only [Set.image_insert_eq, Set.image_singleton, a', b', x', y', K]
  have aux_sym_7163 : ht a' = ht a := (hH K F a').symm
  have aux_sym_8993 : ht b' = ht b := (hH K F b').symm
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  have hb' : b' ≠ 0 := fun h => hb (congrArg Subtype.val h)
  have heq' : a' * x' ^ n + b' * y' ^ n = 1 := Subtype.ext (by simpa [a', b', x', y'] using heq)
  rcases hC d K (hle.trans hF) a' b' x' y' hgen ha' hb' n (by rwa [aux_sym_7163, aux_sym_8993]) heq' with
    h | ⟨hx, hy⟩
  · left
    simpa [a', b', x', y'] using congrArg Subtype.val h
  · exact Or.inr ⟨of_intermediate_field_number_field_lem hx, of_intermediate_field_number_field_lem hy⟩

end AuxNs3019
