import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.PolynomialRings.ArtinGaloisNs1604CoeffProdEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1604
open Set
theorem core_arithmetic_eq_lem_9736 (sumDef_528 : UniformBounds.IsSumIffPred26) : UniformBounds.IsPolynomialRingsExistsPred90 := by
  intro k F K _ _ _ _ _ _ _ _ _ _ _ matrix_linear_le_lem_842 artinGaloisDef_710 _ U N ⟨σ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, z, D, τ, ω, γ₀, ty, hω, f, hf, a0, mvpolyPolySumDef_62⟩ β κ _ _ _ _ s y core_arithmetic_eq_lem_17954 tb
  obtain ⟨Ω, L, S, h_step_hyp_39318, iL, matrixLinearDef_988, h_step_hyp_7564, h_step_hyp_37930, h_step_hyp_18918, h_step_hyp_34248, h_step_hyp_1720, abelianHeightsDef_260, complexAnalyticDef_38, h_step_hyp_11616, h_step_hyp_35354, h_step_hyp_47368, complexAnalyticDef_128, complexAnalyticDef_66, O, φ, t, ξ, val_fld_48, j, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094, h12, h13, h_step_hyp_27294, h_norm_lt_hyp_10, h_norm_lt_hyp_22, h_le_hyp_4630⟩ :=
    polynomial_rings_prop_lem_356 (artin_galois_eq_lem_9000 matrix_linear_le_lem_842 ty.fg) artinGaloisDef_710 ty.tb core_arithmetic_eq_lem_17954 tb τ ty.const ((sumDef_528.1 k F ty.fg σ z D ty.toArtinGaloisNs1316).2 τ ty) ω fun i => (hω i).1
  refine ⟨Ω, L, S, σ, h_step_hyp_39318, iL, matrixLinearDef_988, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, h_step_hyp_7564, h_step_hyp_37930, h_step_hyp_18918, h_step_hyp_34248, h_step_hyp_1720, abelianHeightsDef_260, complexAnalyticDef_38, h_step_hyp_11616, h_step_hyp_35354, h_step_hyp_47368, complexAnalyticDef_128, complexAnalyticDef_66, O, φ, t, z, ξ, val_fld_48, j, MvPowerSeries.coeff γ₀ f,
    h1, ty.tb, h2, h3, h4, ⟨h5, h7.2.1, core_arithmetic_eq_lem_23628⟩, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094, h12, h13, h_step_hyp_27294, h_norm_lt_hyp_10, h_norm_lt_hyp_22, a0, fun γ l => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, γ₀ = Finsupp.equivFunOnFinite.symm γ + δ := exists_add_of_le fun i => (l i).trans_eq (hω i).2.symm
  obtain ⟨_, ⟨n, u, c, hU, rfl⟩, m⟩ := ideal_prime_eq_zero_lem ω (MvPowerSeries.coeff γ₀ f) (CoreArithmeticStepNs2 τ U) (by
    rintro _ ⟨n, u, c, hU, rfl⟩ i
    refine ⟨_, ⟨n, u, fun l => D i (c l), hU, rfl⟩, fun α => ?_⟩
    simp only [coeffSumDef_2, map_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ty.deriv_sum_eq_of_coeff_lem, map_mul, map_add, map_natCast, map_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) δ (Finsupp.equivFunOnFinite.symm γ) ⟨f, hf, by
      rw [← hδ]
      exact ⟨⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]⟩, mvpolyPolySumDef_62⟩⟩
  exact h_le_hyp_4630 U _ _ n u c hU m
end UniformBounds.ArtinGaloisNs1604
