module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank22

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Module

private theorem eq_zero_of_number_field_lem_8 (K : Type) [Field K] [NumberField K] : ht (1 : K) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem finrank_le_of_intermediate_field_number_field_lem_4 {F : Type} [Field F] [NumberField F]
    (K : IntermediateField ℚ F) : finrank ℚ K ≤ finrank ℚ F :=
  K.toSubalgebra.toSubmodule.finrank_le

private theorem intermediate_field_eq_lem_30 {F : Type} [Field F] [CharZero F] (S : Set F)
    (T : Set (IntermediateField.adjoin ℚ S)) (hT : Subtype.val '' T = S) :
    IntermediateField.adjoin ℚ T = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin ℚ S)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, hT]

theorem aux_lem_17669 : auxDef_301 := by
  intro C hC d n hn F _ _ hF x y hxy
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ {(1 : F), 1, x, y}
  let x' : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let y' : K := ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hgen : IntermediateField.adjoin ℚ {(1 : K), 1, x', y'} = ⊤ :=
    intermediate_field_eq_lem_30 _ _ (by simp [Set.image_insert_eq, x', y'])
  have hK : finrank ℚ K ≤ d := (finrank_le_of_intermediate_field_number_field_lem_4 K).trans hF
  have hn' : (C d : ℝ) * (1 + ht (1 : K) + ht (1 : K)) ≤ n := by
    rw [eq_zero_of_number_field_lem_8, add_zero, add_zero, mul_one]
    exact_mod_cast hn
  have heq : (1 : K) * x' ^ n + 1 * y' ^ n = 1 := by
    apply Subtype.ext
    simpa [x', y'] using hxy
  rcases hC d K hK 1 1 x' y' hgen one_ne_zero one_ne_zero n hn' heq with h | h
  · left
    simpa [x', y'] using congrArg (fun z : K => (z : F)) h
  · have aux_sym_1515 : Function.Injective (K.val : K →+* F).toMonoidHom := K.val.injective
    exact Or.inr ⟨aux_sym_1515.isOfFinOrder_iff.mpr h.1, aux_sym_1515.isOfFinOrder_iff.mpr h.2⟩

end AuxNs3019
