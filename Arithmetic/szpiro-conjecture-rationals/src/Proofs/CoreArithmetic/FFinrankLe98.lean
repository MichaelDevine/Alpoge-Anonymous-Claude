import Proofs.WittSubspace.FPolynomialRingsNs1980

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70

theorem finrank_le_lem_98 : IsWittSubspaceEqPred254 := by
  intro h_step_hyp_11990 h_step_hyp_31214 h_eq_hyp_244 h_eq_hyp_9768 h_step_hyp_30744 F _ _ r hr X h_step_hyp_61424 hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, complexAnalyticDef_134, poly_prop_of_coeff_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4, hnc, hgcd⟩ := h_step_hyp_11990 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero h_step_hyp_61424 hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have h_eq_hyp_2124 : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have h_integral_hyp_2 := h_step_hyp_31214 F a c ha hc hb
  rw [h_eq_hyp_2124] at h_integral_hyp_2
  obtain ⟨matrixLinearDef_96, sum_le_lem_288, a₂, hna, h_step_hyp_5964, matrix_linear_eq_lem_13958, h_step_hyp_39554, h_step_hyp_11880⟩ := h_eq_hyp_244 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, norm_le_lem_826, artin_galois_le_lem_2990, h_eq_hyp_4126, h_step_hyp_49480⟩ := h_eq_hyp_244 F r hr (c - a) hb
  obtain ⟨IsSubmoduleAbsExistsPred82, h_step_hyp_48526, c₂, h_step_hyp_14948, core_arithmetic_eq_lem_10570, mvpoly_poly_eq_lem_1066, core_arithmetic_eq_lem_23130, h_step_hyp_24044⟩ := h_eq_hyp_244 F r hr c hc
  obtain ⟨ζ, α, polynomialRingsDef_692, hsa, eα, na1, na2, h_step_hyp_19086⟩ := h_eq_hyp_9768 F r (by omega) a ha
  obtain ⟨ξ, β, artin_galois_le_lem_2234, finrank_le_lem_260, eβ, h_eq_hyp_6010, h_step_hyp_22970, h_eq_hyp_1628⟩ := h_eq_hyp_9768 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, core_arithmetic_le_lem_5014, ideal_norm_ideal_le_fld_2, finrank_le_fld⟩ := h_step_hyp_30744 F a c hc
  refine ⟨⟨a, c, matrixLinearDef_96, ub, IsSubmoduleAbsExistsPred82, sum_le_lem_288, nb, h_step_hyp_48526, a₂, b₂, c₂, ζ, α, ξ, β, polynomialRingsDef_692, artin_galois_le_lem_2234, s₀, t₀, M₀,
    matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, mvpoly_poly_eq_lem_1066, eα, eβ, core_arithmetic_le_lem_5014, hc, ⟨hna, hnb, h_step_hyp_14948, hsa, finrank_le_lem_260, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      complexAnalyticDef_134 := complexAnalyticDef_134
      poly_prop_of_coeff_lem_4 := poly_prop_of_coeff_lem_4
      matrix_det_ne_zero_of_lin_indep_lem_4 := matrix_det_ne_zero_of_lin_indep_lem_4
      core_arithmetic_le_lem_4224 := hnc
      gcd := hgcd
      sum_mem_of_ideal_lem_10 := by linarith
      polynomialRingsDef_692 := ⟨h_step_hyp_5964, h_step_hyp_39554, h_step_hyp_11880⟩
      artin_galois_le_lem_2234 := ⟨norm_le_lem_826, h_eq_hyp_4126, h_step_hyp_49480⟩
      sc := ⟨core_arithmetic_eq_lem_10570, core_arithmetic_eq_lem_23130, h_step_hyp_24044⟩
      val_fld_3494 := ⟨na1, na2, h_step_hyp_19086⟩
      val_fld_3656 := ⟨h_eq_hyp_6010, h_step_hyp_22970, h_eq_hyp_1628⟩
      ideal_norm_ideal_le_fld_2 := ideal_norm_ideal_le_fld_2
      finrank_le_fld := finrank_le_fld }

end Arithmetic2.F
