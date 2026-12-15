module
public import Proofs.WittSubspace.CoreArithmeticNs1378WittSubspaceInf
public import Proofs.CoreArithmetic.CoreArithmeticNs1378PolynomialRingsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer

open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 in
private theorem abelian_heights_prop_lem_630 (hPL : WittSubspaceNs188) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (hC : NcardAbsStruct10 G) (hF : TensorLiouvilleTellNs.IsFinrankExistsPred64 G) : IsAbelianHeightsEqPred954 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hcard, hg1, h_le_hyp_7622, h7, h_le_hyp_13534, hfin⟩ := CoreArithmeticNs1378.log_le_lem_706 hL g (finrank ℚ F) hd
  obtain ⟨hfinite, h_step_hyp_39692⟩ := CoreArithmeticNs1378.ncard_le_lem_64 hG hC hP
  let : Fintype (CoreArithmeticNs1378.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + finrank ℚ F) := by have := hG.core_arithmetic_le_lem_36 (g + 1); omega
  have h_step_hyp_24332 : Fintype.card (CoreArithmeticNs1378.frames g P T) ≤ G^[2] (g + finrank ℚ F) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h_step_hyp_39692.trans hcard
  obtain ⟨𝒢, h𝒢, h_eq_hyp_1326⟩ := hF (G^[2] (g + finrank ℚ F)) P T (CoreArithmeticNs1378.frames g P T) (fun β => β.1)
    (abelian_heights_prop_lem_648 hgg hP) hD h_step_hyp_24332
    (fun β i => artin_galois_prop_lem_1126 hg1 (CoreArithmeticNs1378.artin_galois_prop_lem_594 hS hP (β.2.1 i))) (fun β => β.2.2)
  have h_step_hyp_20206 : IsWittSubspaceMemPred14 (G' (g + finrank ℚ F)) (P.x ∘ T) z := hz
  rcases h_eq_hyp_1326 F z h_le_hyp_7622 (fun f hf => h_step_hyp_20206 f (artin_galois_prop_lem_3028 h_le_hyp_13534 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (abelian_heights_prop_lem_178 h_le_hyp_13534 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have h_step_hyp_48858 : IsWittSubspaceMemPred14 (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => h_step_hyp_20206 f (artin_galois_prop_lem_3028 h7 hf)
    have key := CoreArithmeticNs1378.witt_subspace_prop_of_inf_place_fin_place_lem_12 hPL hG hS hC hP hD z h_step_hyp_48858 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have log_height_le_lem_26 : 1 / ((G^[2] (g + finrank ℚ F) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right log_height_le_lem_26 hH
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) + (Real.log |(discr F : ℝ)| + G' (g + finrank ℚ F))
    linarith

open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 in
private theorem abelian_heights_prop_lem_684 (hPL : WittSubspaceNs188) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (hC : NcardAbsStruct10 G) (hF : CoreArithmeticNs3310.AbelianHeightsPointNs4 G) : IsAbelianHeightsEqPred1016 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  obtain ⟨hcard, hg1, h7, h_le_hyp_13534, hfin⟩ := CoreArithmeticNs1378.log_le_lem_196 hL g (finrank ℚ F)
  obtain ⟨hfinite, h_step_hyp_39692⟩ := CoreArithmeticNs1378.ncard_le_lem_64 hG hC hP
  let : Fintype (CoreArithmeticNs1378.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + 1) := by have := hG.core_arithmetic_le_lem_36 (g + 1); omega
  have h_step_hyp_24332 : Fintype.card (CoreArithmeticNs1378.frames g P T) ≤ G^[2] (g + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h_step_hyp_39692.trans hcard
  obtain ⟨𝒢, h𝒢, h_eq_hyp_1326⟩ := hF (G^[2] (g + 1)) P T (CoreArithmeticNs1378.frames g P T) (fun β => β.1)
    (abelian_heights_prop_lem_648 hgg hP) hD h_step_hyp_24332
    (fun β i => artin_galois_prop_lem_1126 hg1 (CoreArithmeticNs1378.artin_galois_prop_lem_594 hS hP (β.2.1 i))) (fun β => β.2.2)
  have h_step_hyp_20206 : IsWittSubspaceMemPred14 (G' g) (P.x ∘ T) z := hz
  rcases h_eq_hyp_1326 F z (fun f hf => h_step_hyp_20206 f (artin_galois_prop_lem_3028 h_le_hyp_13534 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (abelian_heights_prop_lem_178 h_le_hyp_13534 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have h_step_hyp_48858 : IsWittSubspaceMemPred14 (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => h_step_hyp_20206 f (artin_galois_prop_lem_3028 h7 hf)
    have key := CoreArithmeticNs1378.witt_subspace_prop_of_inf_place_fin_place_lem_12 hPL hG hS hC hP hD z h_step_hyp_48858 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have log_height_le_lem_26 : 1 / ((G^[2] (g + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right log_height_le_lem_26 hH
    have h_le_hyp_4022 := discr_abs_le_lem_22 F
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (g.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero g))
    have h1 := mul_le_mul_of_nonneg_right hfin (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : 0 ≤ 2 * (finrank ℚ F : ℝ) * Real.log (g.factorial : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
    nlinarith

theorem abelian_heights_eq_lem_3118 : CoreArithmeticNs1378 := fun hPL _ _ hL hS hC =>
  ⟨abelian_heights_prop_lem_630 hPL hL hS hC, abelian_heights_prop_lem_684 hPL hL hS hC⟩

end Arithmetic2.CompleteVarieties
