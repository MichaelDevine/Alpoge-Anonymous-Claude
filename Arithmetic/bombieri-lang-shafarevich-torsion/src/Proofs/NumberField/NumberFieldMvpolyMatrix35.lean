import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open MvPolynomial NumberField Module Matrix aux_sym_5167.V.AuxNs1303

theorem aux_lem_22794 (dim : cardDef_142) (coord : AuxNs5600) (basis : derivationDef_78) (ext : AuxNs1087)
    (val : mvpolyRingHomAevalDef_10) (aux_sym_6661 : AuxNs1887) (ready : AuxNs2917) (lift : numberFieldDerivationMvpolyDef_5) (level : numberFieldMvpolyFinrankDef_59)
    (short : linIndepExpDef) (aux_sym_889 : numberFieldDerivationMatrixDef_3) (reindex : AuxNs121) (mono : numberFieldMatrixDef_4) (aux_sym_10951 : logDef_128) :
    auxDef_1365 := by
  intro hreg aux_sym_9549 h_step_5457 hph hra hll hfb hpr F σ _ _ _ a β X L r J 𝒢 𝒢' ε c ξ hcard h_step_47722 hT hc hsurj h_step_25878 halg
  obtain ⟨hs, hγ⟩ := dim ℚ 𝒢 σ (finrank ℚ F) a c hcard hT
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have ha : 1 ≤ a := by omega
  have hX : 2 ≤ X := h_step_47722.2.2.2.1
  have h_step_42221 : auxDef_6511 a β ≤ L := h_step_47722.2.1
  obtain ⟨m, hm, -⟩ := h_step_47722.2.2.2.2
  obtain ⟨aux_sym_5952, h_step_33088, hΛ⟩ := aux_sym_10951 h_step_5457 a β X L m (finrank ℚ F) J ha (by omega) hX h_step_42221 hm
  obtain ⟨h_step_36719, h_step_44752⟩ := ready hreg h_step_5457 𝒢 a β X L J hs h_step_47722
  obtain ⟨N, τ, hτ, hU, hli, hlifts⟩ := lift hll hra hreg aux_sym_9549 coord basis F σ a β X L r 𝒢 𝒢' ε c ξ hX hs hγ
    h_step_36719 hT (fun k => (hc k).1) hsurj h_step_25878 halg
  obtain ⟨h_step_29544, h_step_30482, aux_sym_1515, hrows⟩ := level hreg aux_sym_6661 ext val F σ a β X L N J 𝒢 𝒢' ε c τ hph aux_sym_5952 hs hγ h_step_42221
    h_step_44752 hc hτ hU hli
  obtain ⟨e₀, aux_sym_6395, hball⟩ := short hreg hfb 𝒢 a β X L N J _ ha hs h_step_47722 h_step_29544 h_step_30482
  obtain ⟨e, h_step_42349, he⟩ := reindex F 𝒢.s 𝒢'.s (σ ⊕ Fin r) ε.e (𝒢'.aux_sym_6674 𝒢'.D ξ) e₀ ⟨ε.e.injective, hsurj⟩ aux_sym_6395
  refine ⟨e, h_step_42349, fun s I => ?_⟩
  obtain ⟨I₀, hI⟩ := he s I
  have hM : 2 ≤ X ^ size (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 6) :=
    hX.trans (Nat.le_self_pow (by unfold size; positivity) X)
  obtain ⟨N', hN', aux_sym_5417, h_step_52772⟩ := aux_sym_889 hpr F 𝒢' (σ ⊕ Fin r) 𝒢.s N (auxDef_6511 a β) _ _ ξ _ (𝒢'.D ∘ ε.e) _ _ e₀ hM
    hlifts (fun l => ⟨(h_step_29544.1.2 l).2, aux_sym_1515 l⟩) hrows hball s I₀
  refine ⟨N', hN', aux_sym_5417.trans h_step_33088, ?_⟩
  rw [hI]
  exact mono F s (σ ⊕ Fin r) N' _ _ _ _ hΛ h_step_52772

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
