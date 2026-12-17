module
public import Proofs.NumberField.NumberFieldMvpolyMatrix90
public import Proofs.NumberField.NumberFieldPlacePolyLe15

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

theorem finrank_le_of_number_field_place_lem_5 (hloc : auxDef_2070) {F : Type} [Field F] [NumberField F]
    {a b c x y : F} {E : ℝ} (hc : c ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h_step_25907 : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) (hx1 : x + 1 ≠ 0) (hy1 : y + 1 ≠ 0)
    (hint : ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      w x ≤ 1)
    (h_step_41736 : numberFieldDef_32 (auxDef_6050 a b c) (auxDef_11113 a x y) (auxDef_6359 a x y) E) :
    auxDef_8140 a b x - 1 ≤ E / finrank ℚ F := by
  classical
  have aux_sym_10106 : (6 : F) ≠ 0 := by norm_num
  set S : Finset F := (Finset.univ.image (auxDef_6050 a b c)).filter (· ≠ 0) with h_step_38171
  have hS : ∀ s ∈ S, s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  have h_step_50922 : ∀ j, auxDef_6050 a b c j ≠ 0 → auxDef_6050 a b c j ∈ S := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  have hunit : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) → ∀ j, w (auxDef_6050 a b c j) ≤ 1 := by
    intro w hw j
    by_cases hj : auxDef_6050 a b c j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · exact (hw _ (h_step_50922 j hj)).le
  have h_step_52168 : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    intro w hw
    have aux_sym_8197 : w 6 = 1 := by simpa [auxDef_6050] using hw _ (h_step_50922 3 (by simp [auxDef_6050]))
    have aux_sym_4538 : w c = 1 := by simpa [auxDef_6050] using hw _ (h_step_50922 2 (by simpa [auxDef_6050] using hc))
    have h_step_30130 : w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
      simpa [auxDef_6050] using hw _ (h_step_50922 4 (by simpa [auxDef_6050] using hΔ))
    have aux_sym_10896 : w a ≤ 1 := by simpa [auxDef_6050] using hunit w hw 0
    have aux_sym_8738 : w b ≤ 1 := by simpa [auxDef_6050] using hunit w hw 1
    exact ⟨aux_sym_8197, aux_sym_10896, aux_sym_8738, hint w aux_sym_8197 aux_sym_4538 aux_sym_10896 aux_sym_8738 h_step_30130, h_step_30130⟩
  obtain ⟨p, q, hq, hle⟩ := place_le_of_number_field_finset_lem hloc S hS h_step_25907 hx hy hdy h_step_52168
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have aux_sym_8036 : ∀ i, aux_sym_7507 a x y i ≠ 0 := by
    intro i; fin_cases i <;> simp [aux_sym_7507, hx, hy, hdy, hx1, hy1, h2, aux_sym_10106]
  have aux_sym_5952 := h_step_41736 (fun v _ => auxDef_13320 (p v)) (fun w _ => auxDef_13320 (q w))
    (fun v => by rw [aux_eq_lem_6671]; exact aux_sym_8036 _)
    (fun w => by rw [aux_eq_lem_6671]; exact aux_sym_8036 _)
  have hfin : ∀ w : FinitePlace F, ¬ ((∀ j, auxDef_6050 a b c j ≠ 0 → w (auxDef_6050 a b c j) = 1) ∧
      ∃ _ : Unit, w (auxDef_11113 a x y (auxDef_13320 (q w))) ≠ 1) := by
    rintro w ⟨aux_sym_3246, -, hs⟩
    apply hs
    rw [aux_eq_lem_388]
    refine hq w fun t ht => ?_
    obtain ⟨aux_sym_799, aux_sym_9449⟩ := Finset.mem_filter.1 ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 aux_sym_799
    exact aux_sym_3246 j aux_sym_9449
  simp only [hfin, aux_eq_lem_6671, ite_false, sub_zero] at aux_sym_5952
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc auxDef_8140 a b x - 1 ≤ _ := hle
    _ ≤ E / finrank ℚ F := by rw [AuxNs6255.aux_decl_767]; gcongr

end AuxNs3019.Integral
