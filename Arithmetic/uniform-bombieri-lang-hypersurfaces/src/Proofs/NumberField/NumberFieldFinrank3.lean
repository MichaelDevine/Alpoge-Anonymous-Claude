import Proofs.NumberField.NumberFieldPlaceMvpolyDefs2

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349

theorem aux_lem_10269 : auxDef_2263 := by
  intro h_step_10557 h_step_27543 h_step_1523 h_step_55853 h_step_27139 F _ _ r hr X h_step_54353 hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, aux_sym_10091, aux_sym_10261, aux_sym_1749, hnc, hgcd⟩ := h_step_10557 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero h_step_54353 hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have h_step_12156 : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have h_step_3470 := h_step_27543 F a c ha hc hb
  rw [h_step_12156] at h_step_3470
  obtain ⟨aux_sym_692, aux_sym_2268, a₂, hna, h_step_5218, aux_sym_10896, h_step_34935, h_step_10464⟩ := h_step_1523 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, aux_sym_7573, aux_sym_8738, h_step_23343, h_step_43798⟩ := h_step_1523 F r hr (c - a) hb
  obtain ⟨aux_sym_10152, h_step_42948, c₂, h_step_13192, aux_sym_4688, aux_sym_4538, aux_sym_9929, h_step_21307⟩ := h_step_1523 F r hr c hc
  obtain ⟨ζ, α, aux_sym_6198, hsa, eα, na1, na2, h_step_16884⟩ := h_step_55853 F r (by omega) a ha
  obtain ⟨ξ, β, aux_sym_6682, aux_sym_8090, eβ, h_step_34526, h_step_20350, h_step_9476⟩ := h_step_55853 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, aux_sym_8077, aux_sym_9591, aux_sym_2143⟩ := h_step_27139 F a c hc
  refine ⟨⟨a, c, aux_sym_692, ub, aux_sym_10152, aux_sym_2268, nb, h_step_42948, a₂, b₂, c₂, ζ, α, ξ, β, aux_sym_6198, aux_sym_6682, s₀, t₀, M₀,
    aux_sym_10896, aux_sym_8738, aux_sym_4538, eα, eβ, aux_sym_8077, hc, ⟨hna, hnb, h_step_13192, hsa, aux_sym_8090, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      aux_sym_10091 := aux_sym_10091
      aux_sym_10261 := aux_sym_10261
      aux_sym_1749 := aux_sym_1749
      aux_sym_6833 := hnc
      gcd := hgcd
      aux_sym_6549 := by linarith
      aux_sym_6198 := ⟨h_step_5218, h_step_34935, h_step_10464⟩
      aux_sym_6682 := ⟨aux_sym_7573, h_step_23343, h_step_43798⟩
      sc := ⟨aux_sym_4688, aux_sym_9929, h_step_21307⟩
      aux_sym_5893 := ⟨na1, na2, h_step_16884⟩
      aux_sym_6092 := ⟨h_step_34526, h_step_20350, h_step_9476⟩
      aux_sym_9591 := aux_sym_9591
      aux_sym_2143 := aux_sym_2143 }

end aux_sym_5167.F
