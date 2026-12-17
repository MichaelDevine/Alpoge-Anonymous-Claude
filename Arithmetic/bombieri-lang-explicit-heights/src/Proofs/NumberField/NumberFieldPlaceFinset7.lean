import Proofs.NumberField.NumberFieldPlaceMvpoly109

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs1001
open NumberField V V.AuxNs417

theorem aux_lem_28353 : auxDef_9818 := by
  intro hL S Λ lead hl F _ _ x v h hN hΛ w
  classical
  have h_step_9480 : (1 : ℝ) ≤ (Fintype.card S.σ : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card S.σ)]
  obtain ⟨aux_sym_3452, I, -, -, hle, hxb, hsup, hfr⟩ :=
    hL S Λ lead hl F x v h hN hΛ w.1 _ h_step_9480 (NumberFieldPlaceNs21.card_sum_le_lem_5 S w.1)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if x (I t) / x (aux_sym_3452 (S.β (.inl t))) + 1 = 0 then 2 else 1 with hc
  have h_step_8070 : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if x (I t) / x (aux_sym_3452 (S.β (.inl t))) + 1 = 0 then 2 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hc0 : ∀ t : S.aux_sym_311 lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  have hu : ∀ t, S.aux_sym_8902 lead x (aux_sym_3452, I, c) t ≠ 0 := by
    intro t
    simp only [System.aux_sym_8902, h_step_8070]
    split_ifs with h_step_10388 h0
    · rw [add_zero]
      exact div_ne_zero (hΛ _ h_step_10388) (hxb t)
    · intro h2
      have : (1 : F) = 0 := by linear_combination h2 - h0
      exact one_ne_zero this
    · exact h0
  have hu3 : ∀ t : S.aux_sym_311 lead,
      (if I t.1 ∈ Λ then 1 else w.1 (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t)) ≤ 3 := by
    intro t
    split_ifs with h_step_10388
    · norm_num
    simp only [System.aux_sym_8902, h_step_8070, h_step_10388, ↓reduceIte]
    have hr : w.1 (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    have h2 : w.1 (2 : F) ≤ 2 := by
      calc w.1 (2 : F) = w.1 (1 + 1) := by norm_num
        _ ≤ w.1 1 + w.1 1 := w.1.add_le _ _
        _ = 2 := by rw [map_one]; norm_num
    split_ifs
    · linarith [w.1.add_le (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) 2]
    · linarith [w.1.add_le (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) 1, map_one w.1]
  obtain ⟨h_step_35628, hbound⟩ := hfr c hc0 hu
  refine ⟨(aux_sym_3452, I, c), ⟨h_step_35628, hu⟩, fun I' J' hI' hJ' => ?_⟩
  have aux_sym_8200 : ∏ t : S.aux_sym_311 lead, (if I t.1 ∈ Λ then 1 else w.1 (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t)) ≤
      3 ^ Fintype.card S.σ := by
    calc ∏ t : S.aux_sym_311 lead, (if I t.1 ∈ Λ then 1 else w.1 (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t))
          ≤ ∏ _t : S.aux_sym_311 lead, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => by split_ifs <;> simp) (fun t _ => hu3 t)
      _ = 3 ^ Fintype.card (S.aux_sym_311 lead) := by simp
      _ ≤ 3 ^ Fintype.card S.σ := pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)
  have hP : 0 ≤ ∏ s, w.1 (x (aux_sym_3452 (S.β (.inl s)))) := Finset.prod_nonneg fun s _ => w.1.nonneg _
  have h_step_18868 : (0 : ℝ) ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ := by positivity
  calc w (matrixDef_211 Λ x v I' J') = w.1 (matrixDef_211 Λ x v I' J') := rfl
    _ ≤ _ := hbound I' J' hI' hJ'
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ *
        ((∏ s, w.1 (x (aux_sym_3452 (S.β (.inl s))))) * 3 ^ Fintype.card S.σ *
          w.1 (S.matrixDetDef_8 lead x v (aux_sym_3452, I, c))) := by
      gcongr
    _ = _ := by
      simp only [InfinitePlace.coe_apply, hsup]
      ring

end aux_sym_5167.AuxNs409.AuxNs1001
