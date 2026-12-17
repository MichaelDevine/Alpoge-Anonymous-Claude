import Proofs.NumberField.NumberFieldMvpolyFinrankDefs7
import Proofs.NumberField.NumberFieldPolyFinrankLe31
import Proofs.NumberField.NumberFieldFinrankNormLe6
import Proofs.NumberField.NumberFieldFinrankLog43
import Proofs.NumberField.NumberFieldPlaceFinrankLe75
import Proofs.NumberField.NumberFieldPlaceFinrankEq39
import Proofs.NumberField.NumberFieldValuationFinrankNe
import Proofs.NumberField.NumberFieldPlaceFinrankLe80
import Proofs.NumberField.NumberFieldPlaceFinrankLe78
import Proofs.NumberField.NumberFieldFinrankAlgHomLe2

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open NumberField Module

private theorem exists_of_number_field_place_lem {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (h_step_54353 : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : AuxNs5025 F r, R.AuxNs377 X := by
  obtain ⟨a, c, hc, hac, aux_sym_10091, aux_sym_10261, aux_sym_1749, hnc, hgcd⟩ :=
    finrank_ideal_ne_zero_of_number_field_lem X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h_step_54353 hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have h_step_3470 := finrank_ideal_le_of_number_field_lem_5 a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at h_step_3470
  obtain ⟨aux_sym_692, aux_sym_2268, a₂, hna, h_step_41147, aux_sym_10896, h_step_2435, h_step_25126⟩ := aux_lem_18055 r hr a ha
  obtain ⟨ub, nb, b₂, hnb, h_step_12405, aux_sym_8738, h_step_39165, h_step_30846⟩ := aux_lem_18055 r hr (c - a) hb
  obtain ⟨aux_sym_10152, aux_sym_6833, c₂, h_step_13192, sc₁, aux_sym_4538, sc₂, sc₃⟩ := aux_lem_18055 r hr c hc
  obtain ⟨ζ, α, aux_sym_6198, hsa, eα, aux_sym_5893⟩ := finrank_log_ne_zero_of_number_field_lem_2 r (by omega) a ha
  obtain ⟨ξ, β, aux_sym_6682, aux_sym_8090, eβ, aux_sym_6092⟩ := finrank_log_ne_zero_of_number_field_lem_2 r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, aux_sym_8077, aux_sym_9591, aux_sym_2143⟩ := aux_sym_7186 a c hc
  exact ⟨⟨a, c, aux_sym_692, ub, aux_sym_10152, aux_sym_2268, nb, aux_sym_6833, a₂, b₂, c₂, ζ, α, ξ, β, aux_sym_6198, aux_sym_6682, s₀, t₀, M₀, aux_sym_10896, aux_sym_8738, aux_sym_4538, eα,
      eβ, aux_sym_8077, hc, hna, hnb, h_step_13192, hsa, aux_sym_8090, hM⟩,
    { hX := hac, ha, hb, aux_sym_10091, aux_sym_10261, aux_sym_1749, aux_sym_6833 := hnc, gcd := hgcd, aux_sym_6549 := h_step_3470.trans (by gcongr)
      aux_sym_6198 := ⟨h_step_41147, h_step_2435, h_step_25126⟩, aux_sym_6682 := ⟨h_step_12405, h_step_39165, h_step_30846⟩, sc := ⟨sc₁, sc₂, sc₃⟩, aux_sym_5893, aux_sym_6092, aux_sym_9591, aux_sym_2143 }⟩

private theorem finrank_of_number_field_lem_5 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : AuxNs5025 F r) (hR : R.AuxNs377 X)
    (aux_sym_3898 : δ * aux_sym_4157.ht X - (7 * finrank ℚ F + 5) ≤ aux_sym_4157.ht X - aux_sym_4157.finrankIdealLogDef_6 X)
    (h_step_34892 : (auxDef_4765 (finrank ℚ F) r : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ aux_sym_4157.ht X) :
    aux_sym_5167.aux_sym_349.aux_sym_4804 (finrank ℚ F) r δ (aux_sym_4157.ht X) (auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F)
        (auxDef_2471 R) := by
  obtain ⟨aux_sym_3246, h_step_29876, hunit, h_step_41736⟩ := finrank_le_of_number_field_lem_8 r hr X R hR h_step_34892
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := finrank_norm_ne_zero_of_number_field_lem_2 r hr δ X R hR aux_sym_3898 h_step_34892
  exact ⟨mvpoly_aeval_eq_zero_of_number_field_lem R, ⟨hc, hm⟩, aux_sym_3246, h_step_29876, hunit, h_step_41736, hnc, hlo, hhi⟩

private theorem aux_le_lem_1360 (d r : ℕ) : 5 ≤ auxDef_4765 d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold auxDef_4765 auxDef_12330
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem aux_lem_28064 : aux_sym_5167.aux_sym_349.numberFieldFinrankDef_95 auxDef_4765 := by
  intro F _ _ d r hd hr δ x aux_sym_6035 hδ1 _ _ h_step_3470 h_step_34892
  subst hd
  have h5 : (5 : ℝ) ≤ auxDef_4765 (finrank ℚ F) r * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
    (Nat.cast_le.2 (aux_le_lem_1360 _ r)).trans
      (le_mul_of_one_le_right (by positivity) (le_of_number_field_lem_89 F))
  obtain ⟨X, h_step_54353, hX1, hX, h_step_51427, aux_sym_3898⟩ :=
    place_finrank_ne_zero_of_number_field_lem_6 x δ aux_sym_6035.le hδ1 h_step_3470 (h5.trans h_step_34892)
  obtain ⟨R, hR⟩ := exists_of_number_field_place_lem r hr h_step_54353 hX1 hX
  exact ⟨aux_sym_4157.ht X, auxDef_2471 R, h_step_51427, finrank_of_number_field_lem_5 r hr _ X R hR aux_sym_3898 (h_step_34892.trans h_step_51427)⟩

end aux_sym_4781.AuxNs3872
