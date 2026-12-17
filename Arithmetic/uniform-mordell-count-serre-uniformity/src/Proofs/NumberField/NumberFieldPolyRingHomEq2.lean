module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

private lemma eq_of_number_field_lem_12 {F : Type} [Field F] [NumberField F] (t : F) :
    auxDef_8140 1 (t ^ 2) 0 = ht t / 3 := by
  have aux_sym_6589 : ![(0 : F) ^ 6, 1 ^ 3, (t ^ 2) ^ 2] = ![0, 1, t ^ 4] := by
    ext i; fin_cases i <;> simp; ring
  unfold auxDef_8140 ht
  rw [aux_sym_6589, logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_pow]
  push_cast
  field_simp
  ring

private lemma eq_of_number_field_ring_hom_lem_13 (aux_sym_6661 : numberFieldRingHomDef_6) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (t : F) (aux_sym_9449 : 4 + 27 * t ^ 4 ≠ 0) : ht (f t) = ht t := by
  obtain ⟨C, -, h⟩ := aux_sym_6661
  have hd : 4 * (1 : F) ^ 3 + 27 * (t ^ 2) ^ 2 ≠ 0 := by
    convert aux_sym_9449 using 1; ring
  have h1 := (h F 1 (t ^ 2) 0 t (by ring) hd).2.2.2.2 E f
  rw [map_one, map_pow, map_zero, eq_of_number_field_lem_12, eq_of_number_field_lem_12] at h1
  linarith

theorem eq_of_number_field_ring_hom_lem_8 (aux_sym_6661 : numberFieldRingHomDef_6) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (z : F) : ht (f z) = ht z := by
  by_cases h0 : 4 + 27 * z ^ 4 = 0
  · have hz : z ≠ 0 := by
      rintro rfl; norm_num at h0
    have hi : 4 + 27 * z⁻¹ ^ 4 ≠ 0 := by
      intro h'
      have h'' : 4 * z ^ 4 + 27 = 0 := by
        have h_step_10556 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
        field_simp at h'
        linear_combination h'
      have h_step_3321 : (713 : F) = 0 := by linear_combination 27 * h'' - 4 * h0
      norm_num at h_step_3321
    have key := eq_of_number_field_ring_hom_lem_13 aux_sym_6661 f z⁻¹ hi
    rw [map_inv₀] at key
    unfold ht at key ⊢
    rwa [logHeight₁_inv, logHeight₁_inv] at key
  · exact eq_of_number_field_ring_hom_lem_13 aux_sym_6661 f z h0

end AuxNs3019.Integral
