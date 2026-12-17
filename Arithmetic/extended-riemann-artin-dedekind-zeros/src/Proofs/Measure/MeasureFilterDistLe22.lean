module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasurableMeasureFilterEq11
public import Proofs.Measure.MeasureFilterDist25
public import Proofs.Measure.MeasureZmodFilterLe38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_8 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, aux_sym_2776 * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      AuxNs3837 ((g.β * sc.T) ^ c) Q' →
    ∀ J' : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q' α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ (ξ : AuxStruct302 w (aux_sym_2880 (κ := κ) Q')) (y : AuxStruct302 w (aux_sym_8954 𝓔 N)) (δ : ℝ), Le (zmodFinsetDef_12 1) ξ y δ →
    ∀ (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q'), AuxNs2909 X → AuxNs2909 B →
      aux_sym_6129 (ξ.Y B) ((AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y B) - δ * Θ ^ C -
               aux_sym_7357.aux_decl_302 sc 5 * (1 + AuxNs207.aux_sym_1607 ξ + AuxNs207.aux_sym_1607 y) ≤
        aux_sym_6129 (y.Y X) ((aux_sym_5996 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302).Y X) := by
  classical
  obtain ⟨C₁, c₁, hBs⟩ := AuxNs3637.dist_log_le_lem_35 hH
  obtain ⟨C₂, c₂, h_step_33150⟩ := AuxNs3637.log_nnreal_le_lem_7 hH
  refine ⟨max (max C₁ C₂) 4, max c₁ c₂, ?_⟩
  intro w sc g h_step_31412 ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 Q _ hQ h_step_49029 J Q' _ hQ' h_step_50461 h_step_42649 J'
    ξ y δ h_step_36575 X B h_step_45997 h_step_53770
  have hC₁ : C₁ ≤ max (max C₁ C₂) 4 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) 4 := le_trans (le_max_right _ _) (le_max_left _ _)
  have aux_sym_8179 : 4 ≤ max (max C₁ C₂) 4 := le_max_right _ _
  have h_step_3593 := hBs _ _ hC₁ (le_max_left c₁ c₂) w sc g h_step_31412 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487
    Q' hQ' h_step_50461 J'
  have hMod := h_step_33150 _ _ hC₂ (le_max_right c₁ c₂) w sc g h_step_31412 ε Θ r κ m N ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487
    Q hQ h_step_49029 J Q' hQ' h_step_50461 J'
  have h_step_962 := h_step_31412.aux_sym_4140.1
  set G' : AuxStruct302 w (aux_sym_2880 (κ := κ) Q') := AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302 with hG'
  set W' := aux_sym_5996 (N := N) 𝓔 fun α => (J' α).toAuxStruct96.toAuxStruct302 with hW'
  set W := aux_sym_5996 (N := N) 𝓔 fun α => (J α).toAuxStruct96.toAuxStruct302 with hW
  obtain ⟨B₀, h_step_48580, h_step_47435⟩ := aux_sym_1256.aux_lem_9289 (aux_sym_2880 (κ := κ) Q') h_step_45997.1
  have h_step_5735 : AuxNs2909 (aux_sym_352 B₀ X) := aux_sym_3104.2 ⟨h_step_48580, h_step_45997, h_step_47435⟩
  set aux_sym_9070 : aux_sym_1797 → aux_sym_2880 (κ := κ) Q' := fun o => zmodFinsetDef_12 1 (B₀ o) (X o) with hBt
  have h_step_4390 : AuxNs2909 (aux_sym_352 aux_sym_9070 X) := by
    let e : aux_sym_2880 (κ := κ) Q' × aux_sym_8954 𝓔 N ≃ aux_sym_2880 (κ := κ) Q' × aux_sym_8954 𝓔 N :=
      { toFun := fun p => (zmodFinsetDef_12 1 p.1 p.2, p.2)
        invFun := fun p => (zmodFinsetDef_12 (-1) p.1 p.2, p.2)
        left_inv := fun p => by ext α <;> simp [zmodFinsetDef_12]
        right_inv := fun p => by ext α <;> simp [zmodFinsetDef_12] }
    exact AuxNs2909.comp h_step_5735 (aux_sym_1256.aux_lem_18682 e)
  have h_step_11327 : AuxNs2909 aux_sym_9070 := (aux_sym_3104.1 h_step_4390).1
  have h_step_32350 : Indep aux_sym_9070 X := (aux_sym_3104.1 h_step_4390).2.2
  have h_step_4698 : dist (ξ.Y B₀ ⊞₂ y.Y X) (ξ.Y aux_sym_9070 ⊞₂ y.Y X) ≤ δ := h_step_36575.2 B₀ X h_step_5735
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_step_4698
  set F : w.A.M.F := aux_sym_9505 w.A.toAuxStruct53 B₀ with hF
  have h_step_47210 : dist (G'.Y aux_sym_9070 ⊞₂ F) (W'.Y X ⊞₂ F) ≤ aux_sym_7357.aux_decl_302 sc 4 := h_step_3593 B₀ X h_step_5735
  have h_step_55853 : dist (W.Y X) (W'.Y X) ≤ aux_sym_7357.aux_decl_302 sc 4 := hMod X h_step_45997
  have h_step_45346 : AuxNs3846 F := aux_lem_13361 h_step_48580.1
  have h_step_10659 : aux_sym_34 B₀ F := aux_sym_9660 h_step_48580.1
  have h_step_54810 : AuxNs3846 (ξ.Y B₀) := aux_lem_17726 (A := w.A) (ξ.mean B₀ h_step_48580)
  have h_step_19604 : AuxNs3846 (ξ.Y B₀ ⊞₂ F) := by
    refine aux_lem_17726 (A := w.A) ?_
    rw [aux_sym_6440.aux_eq_lem_2289, ξ.mean B₀ h_step_48580, h_step_45346.aux_sym_181, add_zero]
  have aux_sym_918 := (dist_eq_lem_155 h_step_47435 h_step_54810 h_step_45346 h_step_19604 (ξ.fix B₀ h_step_48580) h_step_10659 (y.fix X h_step_45997) (W'.fix X h_step_45997)).2.1
  have aux_sym_3199 := (dist_eq_lem_155 h_step_47435 h_step_54810 h_step_45346 h_step_19604 (ξ.fix B₀ h_step_48580) h_step_10659 (y.fix X h_step_45997) (aux_sym_7357.aux_sym_7504.aux_sym_10174 X)).2.1
  rw [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at aux_sym_3199
  have h_step_570 : AuxNs3846 (ξ.Y aux_sym_9070) := aux_lem_17726 (A := w.A) (ξ.mean aux_sym_9070 h_step_11327)
  have h_step_24628 : AuxNs3846 (G'.Y aux_sym_9070) := aux_lem_17726 (A := w.A) (G'.mean aux_sym_9070 h_step_11327)
  have h_step_286 : AuxNs3846 (ξ.Y aux_sym_9070 ⊞₂ G'.Y aux_sym_9070) := by
    refine aux_lem_17726 (A := w.A) ?_
    rw [aux_sym_6440.aux_eq_lem_2289, ξ.mean aux_sym_9070 h_step_11327, G'.mean aux_sym_9070 h_step_11327, add_zero]
  have aux_sym_7320 := (dist_eq_lem_155 h_step_32350 h_step_570 h_step_24628 h_step_286 (ξ.fix aux_sym_9070 h_step_11327) (G'.fix aux_sym_9070 h_step_11327) (y.fix X h_step_45997)
    (aux_sym_7357.aux_sym_7504.aux_sym_10174 X)).2.1
  rw [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at aux_sym_7320
  set Y := ξ.Y B₀ ⊞₂ y.Y X with hY
  have P1' : aux_sym_6129 Y (W'.Y X ⊞₂ F) = aux_sym_6129 (ξ.Y B₀) F + aux_sym_6129 (y.Y X) (W'.Y X) := by
    rw [aux_sym_7494 (W'.Y X) F]
    exact aux_sym_918
  have aux_sym_7635 := aux_le_lem_3977 Y (G'.Y aux_sym_9070 ⊞₂ F) (W'.Y X ⊞₂ F)
  rw [P1'] at aux_sym_7635
  have aux_sym_4725 := aux_lem_27896 Y (G'.Y aux_sym_9070) F
  have aux_sym_5959 := aux_le_lem_3977 (G'.Y aux_sym_9070) Y (ξ.Y aux_sym_9070 ⊞₂ y.Y X)
  rw [aux_sym_876 (G'.Y aux_sym_9070) Y, aux_sym_876 (G'.Y aux_sym_9070) (ξ.Y aux_sym_9070 ⊞₂ y.Y X), aux_sym_7320] at aux_sym_5959
  have aux_sym_6145 := aux_le_lem_3977 (y.Y X) (W.Y X) (W'.Y X)
  have h_step_31574 : aux_sym_6129 (ξ.Y aux_sym_9070) (G'.Y aux_sym_9070) = aux_sym_6129 (ξ.Y B) (G'.Y B) := AuxNs3637.aux_eq_lem_10664 ξ G' aux_sym_9070 B h_step_11327 h_step_53770
  have h_step_16964 : AuxNs207.aux_sym_1607 ξ = aux_sym_2804 (ξ.Y B₀) := AuxNs207.aux_eq_lem_14495 ξ B₀ h_step_48580
  have hny : AuxNs207.aux_sym_1607 y = aux_sym_2804 (y.Y X) := AuxNs207.aux_eq_lem_14495 y X h_step_45997
  have h_step_55190 : aux_sym_2804 Y ≤ AuxNs207.aux_sym_1607 ξ + AuxNs207.aux_sym_1607 y := by
    rw [h_step_16964, hny]
    exact aux_sym_7357.aux_sym_7504.aux_le_lem_3726 (ξ.Y B₀) (y.Y X)
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have h_step_22317 : aux_sym_2804 (G'.Y aux_sym_9070) ≤ Θ ^ (max (max C₁ C₂) 4) :=
    (AuxNs3637.le_of_nnreal_lem_16 h_step_31412.aux_sym_4140 hS J' aux_sym_9070 h_step_11327).trans (pow_le_pow_right₀ h_step_36657 aux_sym_8179)
  have hs0 : 0 ≤ AuxNs207.aux_sym_1607 ξ + AuxNs207.aux_sym_1607 y := by
    rw [h_step_16964, hny]
    exact add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) h_step_962
  have h_step_51153 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := Real.rpow_nonneg aux_sym_4786 _
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := Real.rpow_nonneg aux_sym_4786 _
  have h_step_1806 := AuxNs3637.aux_le_lem_9867 sc h_step_962
  have aux_sym_8407 : aux_sym_2804 Y * dist (G'.Y aux_sym_9070 ⊞₂ F) (W'.Y X ⊞₂ F) ≤ (AuxNs207.aux_sym_1607 ξ + AuxNs207.aux_sym_1607 y) * aux_sym_7357.aux_decl_302 sc 4 :=
    mul_le_mul h_step_55190 h_step_47210 dist_nonneg hs0
  have aux_sym_5404 : aux_sym_2804 (G'.Y aux_sym_9070) * dist Y (ξ.Y aux_sym_9070 ⊞₂ y.Y X) ≤ Θ ^ (max (max C₁ C₂) 4) * δ :=
    mul_le_mul h_step_22317 h_step_4698 dist_nonneg (by positivity)
  have aux_sym_9087 : aux_sym_2804 (y.Y X) * dist (W.Y X) (W'.Y X) ≤ AuxNs207.aux_sym_1607 y * aux_sym_7357.aux_decl_302 sc 4 := by
    rw [hny]
    exact mul_le_mul_of_nonneg_left h_step_55853 (aux_sym_6881 _)
  have aux_sym_7089 : (AuxNs207.aux_sym_1607 ξ + AuxNs207.aux_sym_1607 y) * (2 * aux_sym_7357.aux_decl_302 sc 4) ≤ (AuxNs207.aux_sym_1607 ξ + AuxNs207.aux_sym_1607 y) * aux_sym_7357.aux_decl_302 sc 5 :=
    mul_le_mul_of_nonneg_left h_step_1806 hs0
  have aux_sym_4226 : 0 ≤ AuxNs207.aux_sym_1607 y * aux_sym_7357.aux_decl_302 sc 4 := mul_nonneg (by rw [hny]; exact aux_sym_6881 _) h_step_51153
  have aux_sym_3940 : 0 ≤ AuxNs207.aux_sym_1607 ξ * aux_sym_7357.aux_decl_302 sc 4 := mul_nonneg (by rw [h_step_16964]; exact aux_sym_6881 _) h_step_51153
  have a1 := abs_le.1 aux_sym_7635
  have a3 := abs_le.1 aux_sym_5959
  have aux_sym_6438 := abs_le.1 aux_sym_6145
  rw [← h_step_31574]
  nlinarith [a1.1, a1.2, a3.1, a3.2, aux_sym_6438.1, aux_sym_6438.2]

end aux_sym_10207.Filter
