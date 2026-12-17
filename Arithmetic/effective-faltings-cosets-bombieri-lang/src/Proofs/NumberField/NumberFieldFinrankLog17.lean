module
public import Proofs.NumberField.NumberFieldPlaceFinrankLe52
public import Proofs.General.LogLe14

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228

open aux_sym_5167.AuxNs890.aux_sym_7242 in
private theorem aux_lem_28272 (hPL : AuxNs1230) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : AuxNs32.AuxNs263 G)
    (hC : auxDef_3752 G) (hF : aux_sym_340.numberFieldFinrankLogDef_39 G) : auxDef_11593 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hcard, hg1, h_step_27260, h7, h_step_48824, hfin⟩ := AuxNs2419.log_le_lem_365 hL g (finrank ℚ F) hd
  obtain ⟨hfinite, h_step_35042⟩ := AuxNs2419.aux_le_lem_6285 hG hC hP
  let : Fintype (AuxNs2419.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + finrank ℚ F) := by have := hG.aux_sym_117 (g + 1); omega
  have h_step_21567 : Fintype.card (AuxNs2419.frames g P T) ≤ G^[2] (g + finrank ℚ F) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h_step_35042.trans hcard
  obtain ⟨𝒢, h𝒢, h_step_7688⟩ := hF (G^[2] (g + finrank ℚ F)) P T (AuxNs2419.frames g P T) (fun β => β.1)
    (aux_sym_9639 hgg hP) hD h_step_21567
    (fun β i => aux_sym_3880 hg1 (AuxNs2419.aux_lem_6121 hS hP (β.2.1 i))) (fun β => β.2.2)
  have h_step_17875 : auxDef_12161 (G' (g + finrank ℚ F)) (P.x ∘ T) z := hz
  rcases h_step_7688 F z h_step_27260 (fun f hf => h_step_17875 f (aux_sym_10705 h_step_48824 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (aux_lem_7501 h_step_48824 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have h_step_43238 : auxDef_12161 (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => h_step_17875 f (aux_sym_10705 h7 hf)
    have key := AuxNs2419.finrank_log_le_of_number_field_lem_16 hPL hG hS hC hP hD z h_step_43238 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have aux_sym_2075 : 1 / ((G^[2] (g + finrank ℚ F) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right aux_sym_2075 hH
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) + (Real.log |(discr F : ℝ)| + G' (g + finrank ℚ F))
    linarith

open aux_sym_5167.AuxNs890.aux_sym_7242 in
private theorem aux_lem_30835 (hPL : AuxNs1230) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : AuxNs32.AuxNs263 G)
    (hC : auxDef_3752 G) (hF : aux_sym_8946.AuxNs6893 G) : auxDef_12276 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  obtain ⟨hcard, hg1, h7, h_step_48824, hfin⟩ := AuxNs2419.log_le_lem_101 hL g (finrank ℚ F)
  obtain ⟨hfinite, h_step_35042⟩ := AuxNs2419.aux_le_lem_6285 hG hC hP
  let : Fintype (AuxNs2419.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + 1) := by have := hG.aux_sym_117 (g + 1); omega
  have h_step_21567 : Fintype.card (AuxNs2419.frames g P T) ≤ G^[2] (g + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h_step_35042.trans hcard
  obtain ⟨𝒢, h𝒢, h_step_7688⟩ := hF (G^[2] (g + 1)) P T (AuxNs2419.frames g P T) (fun β => β.1)
    (aux_sym_9639 hgg hP) hD h_step_21567
    (fun β i => aux_sym_3880 hg1 (AuxNs2419.aux_lem_6121 hS hP (β.2.1 i))) (fun β => β.2.2)
  have h_step_17875 : auxDef_12161 (G' g) (P.x ∘ T) z := hz
  rcases h_step_7688 F z (fun f hf => h_step_17875 f (aux_sym_10705 h_step_48824 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (aux_lem_7501 h_step_48824 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have h_step_43238 : auxDef_12161 (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => h_step_17875 f (aux_sym_10705 h7 hf)
    have key := AuxNs2419.finrank_log_le_of_number_field_lem_16 hPL hG hS hC hP hD z h_step_43238 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have aux_sym_2075 : 1 / ((G^[2] (g + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right aux_sym_2075 hH
    have h_step_14704 := log_le_lem_384 F
    have aux_sym_5417 : 0 ≤ Real.log (g.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero g))
    have h1 := mul_le_mul_of_nonneg_right hfin (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : 0 ≤ 2 * (finrank ℚ F : ℝ) * Real.log (g.factorial : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
    nlinarith

theorem aux_lem_32083 : AuxNs2419 := fun hPL _ _ hL hS hC =>
  ⟨aux_lem_28272 hPL hL hS hC, aux_lem_30835 hPL hL hS hC⟩

end aux_sym_5167.AuxNs416
