module
public import Proofs.ArtinGalois.ArtinGaloisNs908ArtinGalois482

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement ArtinGaloisNs908

theorem artin_galois_eq_lem_3974 : IsArtinGaloisEqPred2122 := by
  intro hV G G' hL F K _ _ _ _ P t y D g H hM hD hP h_step_hyp_35220
  obtain ⟨hG, hGG'⟩ := hL
  have mono : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi =>
    ((core_arithmetic_eq_lem_4820 G hG).2.2.2.1 i 99 g g hi le_rfl).trans (hGG' g)
  have polynomialRingsDef_100 : ∀ i, i ≤ 99 → (G^[i] g : ℝ) ≤ G' g := fun i hi => by exact_mod_cast mono i hi
  have hH : 0 ≤ H := (coeff_le_lem_48 P 0 0).1.trans h_step_hyp_35220
  refine ⟨(ncard_abs_le_lem_28 hV hG hM hP hD).trans (by exact_mod_cast mono 6 (by norm_num)), ?_⟩
  intro a b ha hb
  refine ⟨fun f hf => ?_, fun ha0 => ?_, fun h_eq_hyp_8248 => ?_⟩
  · rcases hf with rfl | rfl | rfl | rfl
    · exact artin_galois_prop_lem_2054 (artin_galois_eventually_lem_68 hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact artin_galois_prop_lem_2054 (combinatorics_graph_eventually_lem_20 hG hH ha hb) ((mono 1 (by norm_num)))
        (by gcongr; simpa using mono 1 (by norm_num))
    · exact artin_galois_prop_lem_2054 (artin_galois_eventually_lem_58 hG hM hP h_step_hyp_35220 ha) (mono 4 (by norm_num))
        (by gcongr; simpa using mono 4 (by norm_num))
    · exact artin_galois_prop_lem_2054 (artin_galois_prop_lem_1546 hG hM hP h_step_hyp_35220 hD ha) (mono 12 (by norm_num))
        (by gcongr; simpa using mono 12 (by norm_num))
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((ncard_abs_eq_zero_lem_20 hV hG hM hP h_step_hyp_35220 ha ha0).trans (by exact_mod_cast mono 6 (by norm_num)))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      have : 0 ≤ 1 + H + ht (value_2 O t) + ht (value_2 O y) := by
        have := log_height_le_lem_50 (value_2 O t); have := log_height_le_lem_50 (value_2 O y); linarith
      exact mul_le_mul_of_nonneg_right (polynomialRingsDef_100 6 (by norm_num)) this
  · refine (Set.encard_le_encard fun O hO => ?_).trans
      ((ncard_abs_le_lem_18 hV hG hM hP h_step_hyp_35220 ha hb h_eq_hyp_8248).trans (by exact_mod_cast mono 20 (by norm_num)))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    have : 0 ≤ 1 + H + ht (value_2 O a) := by have := log_height_le_lem_50 (value_2 O a); linarith
    exact mul_le_mul_of_nonneg_right (polynomialRingsDef_100 20 (by norm_num)) this

end Corollaries.Curves
