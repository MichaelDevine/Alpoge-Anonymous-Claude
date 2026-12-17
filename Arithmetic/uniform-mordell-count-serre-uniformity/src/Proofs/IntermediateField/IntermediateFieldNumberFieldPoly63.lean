module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation61

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs2153

theorem aux_lem_12808 : auxDef_13390 := by
  intro hV G G' hL F K _ _ _ _ P t y D g H hM hD hP h_step_31056
  obtain ⟨hG, hGG'⟩ := hL
  have mono : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    ((aux_lem_6251 G hG).2.2.2.1 i 99 g g hi le_rfl).trans (hGG' g)
  have aux_sym_890 : ∀ i, i ≤ 99 → (G^[i] g : ℝ) ≤ G' g := fun i hi => by exact_mod_cast mono i hi
  have hH : 0 ≤ H := (coeff_le_of_poly_lem_8 P 0 0).1.trans h_step_31056
  refine ⟨(le_of_derivation_poly_lem_3 hV hG hM hP hD).trans (by exact_mod_cast mono 6 (by norm_num)), ?_⟩
  intro a b ha hb
  refine ⟨fun f hf => ?_, fun ha0 => ?_, fun h_step_47264 => ?_⟩
  · rcases hf with rfl | rfl | rfl | rfl
    · exact aux_lem_21971 (aux_lem_10383 hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact aux_lem_21971 (aux_lem_18978 hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact aux_lem_21971 (aux_lem_8840 hG hM hP h_step_31056 ha) (mono 4 (by norm_num))
        (by gcongr; simpa using mono 4 (by norm_num))
    · exact aux_lem_21971 (of_derivation_poly_lem_4 hG hM hP h_step_31056 hD ha) (mono 12 (by norm_num))
        (by gcongr; simpa using mono 12 (by norm_num))
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((eq_zero_of_poly_lem_33 hV hG hM hP h_step_31056 ha ha0).trans (by exact_mod_cast mono 6 (by norm_num)))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      have : 0 ≤ 1 + H + ht (aux_sym_42 O t) + ht (aux_sym_42 O y) := by
        have := aux_le_lem_3525 (aux_sym_42 O t); have := aux_le_lem_3525 (aux_sym_42 O y); linarith
      exact mul_le_mul_of_nonneg_right (aux_sym_890 6 (by norm_num)) this
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((le_of_derivation_poly_lem_2 hV hG hM hP h_step_31056 ha hb h_step_47264).trans (by exact_mod_cast mono 20 (by norm_num)))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    have : 0 ≤ 1 + H + ht (aux_sym_42 O a) := by have := aux_le_lem_3525 (aux_sym_42 O a); linarith
    exact mul_le_mul_of_nonneg_right (aux_sym_890 20 (by norm_num)) this

end AuxNs3019.AuxNs6255
