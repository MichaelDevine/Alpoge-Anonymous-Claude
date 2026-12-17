module
public import Proofs.NumberField.NumberFieldMvpolyPoly69

@[expose] public section

namespace AuxNs3019.AuxNs4487

private theorem of_complex_lem_316 {S : Set ℂ} (hS : complexNormDef_10 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    complexNormDef_10 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem eq_zero_of_complex_lem_45 {T : Set ℂ} (hT : Collinear ℝ T) {O U z : ℂ}
    (hO : O ∈ T) (hU : U ∈ T) (h_step_30176 : O ≠ U) (hz : z ∈ T) : ((z - O) / (U - O)).im = 0 := by
  obtain ⟨v, aux_sym_6589⟩ := (collinear_iff_of_mem hO).1 hT
  obtain ⟨r, hr⟩ := aux_sym_6589 z hz
  obtain ⟨s, hs⟩ := aux_sym_6589 U hU
  have aux_sym_4750 : (s : ℂ) * v ≠ 0 := by
    have hd := sub_ne_zero.2 h_step_30176.symm
    rwa [hs, vadd_eq_add, add_sub_cancel_right, Complex.real_smul] at hd
  have aux_sym_10642 : v ≠ 0 := right_ne_zero_of_mul aux_sym_4750
  rw [hr, hs, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
    Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ aux_sym_10642, ← Complex.ofReal_div,
    Complex.ofReal_im]

private theorem eq_of_complex_lem_635 {O U z : ℂ} (h_step_30176 : O ≠ U)
    (hz : ((z - O) / (U - O)).im = 0) : z = ((z - O) / (U - O)).re • (U - O) + O := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_step_30176.symm
  have aux_sym_8919 : (((z - O) / (U - O)).re : ℂ) = (z - O) / (U - O) :=
    Complex.ext (by simp) (by simp [hz])
  rw [Complex.real_smul, aux_sym_8919, div_mul_cancel₀ _ hd, sub_add_cancel]

theorem aux_lem_4648 : auxDef_9940 := by
  intro B h_step_18444 S T hS hTS hB hT
  have h_step_34827 : (B : ℕ∞) < T.encard := (ENat.natCast_lt_natCast.2 B.lt_succ_self).trans hB
  have h_step_53592 : 1 < T.encard := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left 1 B) hB
  obtain ⟨O, h_step_50906, U, hUT, h_step_30176⟩ := Set.one_lt_encard_iff_nontrivial.1 h_step_53592
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_step_30176.symm
  set φ : ℂ → ℂ := fun z ↦ (z - O) / (U - O) with hφ
  have hinj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  refine ⟨{z ∈ S | (φ z).im = 0}, Set.sep_subset _ _, ?_, ?_⟩
  · have h_step_38824 : (B : ℕ∞) < {w ∈ φ '' S | w.im = 0}.encard := by
      refine h_step_34827.trans_le ((hinj.injOn.encard_image).symm.le.trans (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hTS hz, rfl⟩, eq_zero_of_complex_lem_45 hT h_step_50906 hUT h_step_30176 hz⟩
    have h0 : (0 : ℂ) ∈ φ '' S := ⟨O, hTS h_step_50906, by simp [hφ]⟩
    have h1 : (1 : ℂ) ∈ φ '' S := ⟨U, hTS hUT, div_self hd⟩
    calc (S \ {z ∈ S | (φ z).im = 0}).encard
        = (φ '' (S \ {z ∈ S | (φ z).im = 0})).encard := (hinj.injOn.encard_image).symm
      _ ≤ {w ∈ φ '' S | w.im ≠ 0}.encard := by
          refine Set.encard_le_encard ?_
          rintro _ ⟨z, ⟨h_step_3067, hz⟩, rfl⟩
          exact ⟨⟨z, h_step_3067, rfl⟩, fun h ↦ hz ⟨h_step_3067, h⟩⟩
      _ ≤ 4 := h_step_18444 _ (of_complex_lem_316 hS (hTS h_step_50906) (hTS hUT)) h0 h1 h_step_38824
  · refine collinear_iff_exists_forall_eq_smul_vadd _ |>.2 ⟨O, U - O, fun z hz ↦ ?_⟩
    exact ⟨(φ z).re, eq_of_complex_lem_635 h_step_30176 hz.2⟩

end AuxNs3019.AuxNs4487
