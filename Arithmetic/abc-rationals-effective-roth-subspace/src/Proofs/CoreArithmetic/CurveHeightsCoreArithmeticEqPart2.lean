import Proofs.WittSubspace.CurveHeightsFieldWittSubspace244

noncomputable section
namespace ExplicitBounds.CurveHeights
open Arithmetic2
open NumberField Polynomial _root_.ExplicitBounds.Curves

theorem core_arithmetic_eq_lem_6856 : IsMvpolyPolyFinrankExistsPred34 wittSubspaceDef_244 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_eq_hyp_6070 hJt
  rw [← zero_add Q] at h_eq_hyp_6070
  obtain ⟨core_arithmetic_eq_lem_3242, hX1, hXD, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := mvpoly_poly_exists_of_finrank_lem a N d F hd G α β lam hD s t hst
  have hc1 := (core_arithmetic_le_lem_5578 (Curves.IsAbelianHeightsLePred62
      (Curves.IsCombinatoricsGraphLePred84 Curves.combinatoricsGraphDef_424)
    Curves.IsAbelianHeightsLePred40) (Curves.mvpolyPolyInjDef_10
        (Curves.matrixLinearDef_1178 Curves.combinatoricsGraphDef_424) Curves.mvpolyPolyDef_704)
    (Curves.abelianHeightsDef_626 Curves.combinatoricsGraphDef_424) a N d 0 Q).2.2.2.1
  have hcR : (Curves.IsAbelianHeightsLePred62 (Curves.IsCombinatoricsGraphLePred84 Curves.combinatoricsGraphDef_424)
      Curves.IsAbelianHeightsLePred40 a N d : ℝ) *
      polynomialRingsDef_362 G α β lam < AbcStatement.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h_eq_hyp_6070
  rcases polynomial_rings_eq_of_mvpoly_poly_lem_560 with h_step_hyp_47216 | ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, m0, z, h_step_hyp_46990, h_mem_hyp_750, polyCoeffSumDef_2, h_step_hyp_51656, h_step_hyp_44044, polynomial_rings_eq_lem_148, abs_eq_lem_1044, h_step_hyp_45502, hz,
    hlo, mvpoly_poly_ideal_exists_lem_42, hm0, h_step_hyp_21172, matrix_linear_le_lem_662, hxz⟩
  · linarith
  obtain ⟨E₃, val_fld_2138, h_step_hyp_24206, h_step_hyp_33070⟩ := mvpoly_poly_finrank_le_lem_10 a N d F hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 _
    (by positivity) h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  set c1 := Curves.IsAbelianHeightsLePred62 (Curves.IsCombinatoricsGraphLePred84 Curves.combinatoricsGraphDef_424)
      Curves.IsAbelianHeightsLePred40
  have hΛ : 0 ≤ (c1 a N d : ℝ) * polynomialRingsDef_362 G α β lam := by positivity
  have h_log_hyp_186 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      AbcStatement.ht t + c1 a N d * polynomialRingsDef_362 G α β lam := by simpa [Curves.polynomialRingsDef_428] using hz 0
  have h_log_hyp_204 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      AbcStatement.ht t + c1 a N d * polynomialRingsDef_362 G α β lam := by simpa [Curves.polynomialRingsDef_428] using hz 2
  obtain ⟨E, h_step_hyp_4904, h_step_hyp_13068, h_step_hyp_4140, h_eq_hyp_6414⟩ := mvpoly_poly_finrank_ne_zero_lem_4 a N d F hd ArtinGaloisNs1534 m0 z E₃ _ _ hΛ
    (by linarith) val_fld_2138 h_step_hyp_46990 polyCoeffSumDef_2 abs_eq_lem_1044 h_log_hyp_186 h_log_hyp_204 hm0 h_step_hyp_21172 matrix_linear_le_lem_662 hxz fun q => (h_step_hyp_45502 q).2.2
  obtain ⟨h_lt_hyp_600, -, h_le_hyp_3318, matrix_linear_eq_lem_12664, h_le_hyp_8702, h_step_hyp_53892, h_log_hyp_144, h_step_hyp_2296, h_step_hyp_15620, h_finrank_eq_hyp_24, h_step_hyp_20816⟩ :=
    polynomial_rings_le_lem_568 c1 (Curves.mvpolyPolyInjDef_10 (Curves.matrixLinearDef_1178 Curves.combinatoricsGraphDef_424) Curves.mvpolyPolyDef_704)
      (Curves.abelianHeightsDef_626 Curves.combinatoricsGraphDef_424) a N d 0 Q hD.a1 hD.N2 core_arithmetic_eq_lem_3242 _ _ _
          (artinGaloisDef E) hX1 h_eq_hyp_6070 hlo mvpoly_poly_ideal_exists_lem_42
      (by linarith)
  have h_lt_hyp_1466 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t :=
    hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
      (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t = J at *
  generalize (AbcStatement.ht t + c1 a N d * polynomialRingsDef_362 G α β lam) / J = τ at *
  refine ⟨J, ArtinGaloisNs1534, m0, z, τ, E, h_lt_hyp_1466, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans h_le_hyp_3318,
    h_le_hyp_8702, fun l => ⟨?_, ?_⟩, fun i => ⟨(h_step_hyp_45502 i).1, fun m => ?_, (h_step_hyp_45502 i).2.2⟩, h_step_hyp_15620, h_finrank_eq_hyp_24, h_step_hyp_4904, h_step_hyp_20816,
    fun p _ σ h_step_hyp_49208 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(Curves.polynomialRingsDef_428 a l)) * h_step_hyp_53892)
  · fin_cases l <;> simp [Curves.polynomialRingsDef_428] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((h_step_hyp_45502 i).2.1 m) (Nat.cast_nonneg Q)).trans matrix_linear_eq_lem_12664
  · obtain ⟨h_eq_zero_hyp_70, h_step_hyp_50438, h_ne_zero_hyp_486, hx', hm', h_sum_hyp_324⟩ := h_eq_hyp_6414 p σ h_step_hyp_49208
    exact ⟨_, _, _, h_eq_zero_hyp_70, h_step_hyp_33070 p σ (fun h => h_step_hyp_49208 (h.trans h_step_hyp_13068)) hkp, h_step_hyp_50438, h_ne_zero_hyp_486, hx', hm', h_sum_hyp_324⟩

end ExplicitBounds.CurveHeights
