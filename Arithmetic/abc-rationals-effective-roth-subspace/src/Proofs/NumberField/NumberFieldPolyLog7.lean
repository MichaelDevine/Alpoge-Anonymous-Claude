import Proofs.WittVector.WittNumberFieldMvpoly56

noncomputable section
namespace aux_sym_4781.AuxNs1710
open aux_sym_5167
open NumberField Polynomial _root_.aux_sym_4781.AuxNs6255

theorem aux_lem_8791 : wittNumberFieldMvpolyDef_11 auxDef_2903 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_step_34892 hJt
  rw [← zero_add Q] at h_step_34892
  obtain ⟨aux_sym_1538, hX1, hXD, aux_sym_4595⟩ := number_field_mvpoly_ne_zero_lem_2 a N d F hd G α β lam hD s t hst
  have hc1 := (aux_le_lem_8764 (AuxNs6255.auxDef_7748
      (AuxNs6255.auxDef_14258 AuxNs6255.auxDef_8448)
    AuxNs6255.auxDef_4872) (AuxNs6255.auxDef_9253
        (AuxNs6255.auxDef_10309 AuxNs6255.auxDef_8448) AuxNs6255.auxDef_6623)
    (AuxNs6255.auxDef_10293 AuxNs6255.auxDef_8448) a N d 0 Q).2.2.2.1
  have hcR : (AuxNs6255.auxDef_7748 (AuxNs6255.auxDef_14258 AuxNs6255.auxDef_8448)
      AuxNs6255.auxDef_4872 a N d : ℝ) *
      numberFieldDef_65 G α β lam < aux_sym_4157.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h_step_34892
  rcases aux_sym_4595 with h_step_41736 | ⟨aux_sym_5294, α₁, β₁, h_step_20242, m0, z, h_step_41516, h_step_9309, aux_sym_4071, h_step_45747, h_step_38914, aux_sym_446, aux_sym_7610, h_step_40165, hz,
    hlo, aux_sym_10764, hm0, h_step_18726, aux_sym_3145, hxz⟩
  · linarith
  obtain ⟨E₃, aux_sym_3652, h_step_21444, h_step_29144⟩ := witt_number_field_ne_zero_lem a N d F hd aux_sym_5294 α₁ β₁ h_step_20242 _
    (by positivity) h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  set c1 := AuxNs6255.auxDef_7748 (AuxNs6255.auxDef_14258 AuxNs6255.auxDef_8448)
      AuxNs6255.auxDef_4872
  have hΛ : 0 ≤ (c1 a N d : ℝ) * numberFieldDef_65 G α β lam := by positivity
  have h_step_19906 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      aux_sym_4157.ht t + c1 a N d * numberFieldDef_65 G α β lam := by simpa [AuxNs6255.auxDef_4596] using hz 0
  have h_step_21560 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      aux_sym_4157.ht t + c1 a N d * numberFieldDef_65 G α β lam := by simpa [AuxNs6255.auxDef_4596] using hz 2
  obtain ⟨E, h_step_4308, h_step_11519, h_step_3645, h_step_36968⟩ := witt_number_field_ne_zero_lem_4 a N d F hd aux_sym_5294 m0 z E₃ _ _ hΛ
    (by linarith) aux_sym_3652 h_step_41516 aux_sym_4071 aux_sym_7610 h_step_19906 h_step_21560 hm0 h_step_18726 aux_sym_3145 hxz fun q => (h_step_40165 q).2.2
  obtain ⟨h_step_15765, -, h_step_12133, aux_sym_9943, h_step_31128, h_step_47702, h_step_14453, h_step_1968, h_step_13788, h_step_33369, h_step_18418⟩ :=
    aux_le_lem_3081 c1 (AuxNs6255.auxDef_9253 (AuxNs6255.auxDef_10309 AuxNs6255.auxDef_8448) AuxNs6255.auxDef_6623)
      (AuxNs6255.auxDef_10293 AuxNs6255.auxDef_8448) a N d 0 Q hD.a1 hD.N2 aux_sym_1538 _ _ _
          (aux_sym_17 E) hX1 h_step_34892 hlo aux_sym_10764
      (by linarith)
  have h_step_35628 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * aux_sym_4157.ht t :=
    hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
      (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
  generalize ((10 * max a d : ℕ) : ℝ) * aux_sym_4157.ht t = J at *
  generalize (aux_sym_4157.ht t + c1 a N d * numberFieldDef_65 G α β lam) / J = τ at *
  refine ⟨J, aux_sym_5294, m0, z, τ, E, h_step_35628, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans h_step_12133,
    h_step_31128, fun l => ⟨?_, ?_⟩, fun i => ⟨(h_step_40165 i).1, fun m => ?_, (h_step_40165 i).2.2⟩, h_step_13788, h_step_33369, h_step_4308, h_step_18418,
    fun p _ σ h_step_43532 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(AuxNs6255.auxDef_4596 a l)) * h_step_47702)
  · fin_cases l <;> simp [AuxNs6255.auxDef_4596] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((h_step_40165 i).2.1 m) (Nat.cast_nonneg Q)).trans aux_sym_9943
  · obtain ⟨h_step_22821, h_step_44633, h_step_14128, hx', hm', h_step_49645⟩ := h_step_36968 p σ h_step_43532
    exact ⟨_, _, _, h_step_22821, h_step_29144 p σ (fun h => h_step_43532 (h.trans h_step_11519)) hkp, h_step_44633, h_step_14128, hx', hm', h_step_49645⟩

end aux_sym_4781.AuxNs1710
