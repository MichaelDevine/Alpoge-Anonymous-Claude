import Proofs.WittSubspace.CoreArithmeticNs524WittSubspaceLe

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
open WittSubspaceNs424 NumberField Height MvPolynomial Module V V.PolynomialRingsNs106 Finset

private theorem witt_subspace_eq_of_fin_place_lem_24 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {a : F}
    (ha : w a < 1) : w (a + 1) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w _ _).trans (max_le ha.le (by simp))
  · by_contra h2
    push_neg at h2
    have h3 : w (1 : F) ≤ max (w (a + 1)) (w (-a)) := by
      have := FinitePlace.add_le w (a + 1) (-a)
      simpa using this
    rw [map_one, map_neg_eq_map] at h3
    have := max_lt h2 ha
    linarith

open Classical in
theorem witt_subspace_eq_lem_1038 : IsWittSubspaceEqPred1168 := by
  intro hLP S Λ lead hl F _ _ x v h hN hΛ w
  obtain ⟨matrixLinearDef_486, I, hI, hbl, hle, hxb, hsup, hfr⟩ := hLP S Λ lead hl F x v h hN hΛ w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact WittSubspaceNs582.sum_le_of_fin_place_lem_8 w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t =>
    if I t ∈ Λ then 0 else if w (x (I t) / x (matrixLinearDef_486 (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have h_exp_le_hyp_16 : ∀ t, (((c t : ℕ)) : F) =
      if I t ∈ Λ then 0 else if w (x (I t) / x (matrixLinearDef_486 (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hr : ∀ t, w (x (I t) / x (matrixLinearDef_486 (S.β (.inl t)))) ≤ 1 := fun t => by
    rw [map_div₀]
    exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
  have hout : ∀ t : S.WittSubspaceNs64 lead, I t.1 ∉ Λ → w (S.wittSubspaceDef_840 lead x (matrixLinearDef_486, I, c) t) = 1 := by
    intro t ht
    simp only [System.wittSubspaceDef_840, h_exp_le_hyp_16, if_neg ht]
    split_ifs with h1
    · simpa using h1
    · exact witt_subspace_eq_of_fin_place_lem_24 w (lt_of_le_of_ne (hr t.1) h1)
  have core_arithmetic_prop_lem_2620 : ∀ t : S.WittSubspaceNs64 lead, I t.1 ∈ Λ →
      S.wittSubspaceDef_840 lead x (matrixLinearDef_486, I, c) t = x (I t.1) / x (matrixLinearDef_486 (S.β (.inl t.1))) := by
    intro t ht
    simp only [System.wittSubspaceDef_840, h_exp_le_hyp_16, if_pos ht]
    simp
  have hu : ∀ t, S.wittSubspaceDef_840 lead x (matrixLinearDef_486, I, c) t ≠ 0 := by
    intro t
    by_cases ht : I t.1 ∈ Λ
    · rw [core_arithmetic_prop_lem_2620 t ht]
      exact div_ne_zero (hΛ _ ht) (hxb t.1)
    · intro h0
      have := hout t ht
      rw [h0, map_zero] at this
      exact zero_ne_one this
  have hc0 : ∀ t : S.WittSubspaceNs64 lead, I t.1 ∈ Λ → c t.1 = 0 := fun t ht => by simp [hc, ht]
  obtain ⟨h_lt_hyp_1466, hbound⟩ := hfr c hc0 hu
  refine ⟨(matrixLinearDef_486, I, c), ⟨h_lt_hyp_1466, hu⟩, ?_, fun I' J' hI' hJ' => ?_⟩
  · rintro ⟨t, ht⟩
    by_cases h_mem_hyp_850 : I t.1 ∈ Λ
    · refine ⟨I t.1, h_mem_hyp_850, matrixLinearDef_486 (S.β (.inl t.1)), (hbl t.1).trans (hI t.1).symm, ?_⟩
      rw [core_arithmetic_prop_lem_2620 t h_mem_hyp_850] at ht
      have hlt := lt_of_le_of_ne (hr t.1) ht
      rw [map_div₀] at hlt
      exact (div_lt_one (w.1.pos (hxb t.1))).mp hlt
    · exact absurd (hout t h_mem_hyp_850) ht
  · have hU : (∏ t : S.WittSubspaceNs64 lead, if I t.1 ∈ Λ then 1 else w.1 (S.wittSubspaceDef_840 lead x (matrixLinearDef_486, I, c) t)) = 1 :=
      Finset.prod_eq_one fun t _ => by
        split_ifs with ht
        · rfl
        · exact hout t ht
    calc w (abelianHeightsDef_496 Λ x v I' J') = w.1 (abelianHeightsDef_496 Λ x v I' J') := rfl
      _ ≤ _ := hbound I' J' hI' hJ'
      _ = _ := by
        rw [hU]
        simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs524
