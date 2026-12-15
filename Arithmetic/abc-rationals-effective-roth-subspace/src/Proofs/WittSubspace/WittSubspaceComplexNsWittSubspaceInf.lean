import Proofs.PolynomialRings.WittSubspaceComplexNsPolynomialRingsNs1704
import Proofs.PolynomialRings.WittSubspaceComplexNsAbsLe1164
import Proofs.CoreArithmetic.WittSubspaceComplexNsCoreArithmeticLe
import Proofs.CoreArithmetic.WittSubspaceComplexNsMvpolyPolyFinrank
import Proofs.WittSubspace.WittSubspaceComplexNsDiscrAbsLe
import Proofs.WittSubspace.WittSubspaceComplexNsComplexNormLe240
import Proofs.PolynomialRings.WittSubspaceComplexNsIdealNormIdeal
import Proofs.WittSubspace.WittSubspaceComplexNsPrimeSpectrumFin
import Proofs.WittSubspace.WittSubspaceComplexNsHelpersDiscrAbsLe
import Proofs.CombinatoricsGraph.ExplicitBoundsMono

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open NumberField Module

private theorem witt_subspace_prop_of_inf_place_finrank_lem_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (h_step_hyp_61424 : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : PolynomialRingsNs1704 F r, R.CoreArithmeticNs190 X := by
  obtain ⟨a, c, hc, hac, complexAnalyticDef_134, poly_prop_of_coeff_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4, hnc, hgcd⟩ :=
    ideal_finrank_ne_zero_of_inf_place_exp_lem X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h_step_hyp_61424 hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have h_integral_hyp_2 := ideal_norm_ideal_finrank_le_lem_4 a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at h_integral_hyp_2
  obtain ⟨matrixLinearDef_96, sum_le_lem_288, a₂, hna, h_step_hyp_46578, matrix_linear_eq_lem_13958, h_step_hyp_2830, h_step_hyp_28418⟩ := supp_abs_exists_lem r hr a ha
  obtain ⟨ub, nb, b₂, hnb, h_step_hyp_14066, artin_galois_le_lem_2990, h_step_hyp_44326, h_step_hyp_34984⟩ := supp_abs_exists_lem r hr (c - a) hb
  obtain ⟨IsSubmoduleAbsExistsPred82, core_arithmetic_le_lem_4224, c₂, h_step_hyp_14948, sc₁, mvpoly_poly_eq_lem_1066, sc₂, sc₃⟩ := supp_abs_exists_lem r hr c hc
  obtain ⟨ζ, α, polynomialRingsDef_692, hsa, eα, val_fld_3494⟩ := finrank_log_abs_exists_lem r (by omega) a ha
  obtain ⟨ξ, β, artin_galois_le_lem_2234, finrank_le_lem_260, eβ, val_fld_3656⟩ := finrank_log_abs_exists_lem r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, core_arithmetic_le_lem_5014, ideal_norm_ideal_le_fld_2, finrank_le_fld⟩ := coeff_sum_eq_zero_of_nat_deg_lem_2 a c hc
  exact ⟨⟨a, c, matrixLinearDef_96, ub, IsSubmoduleAbsExistsPred82, sum_le_lem_288, nb, core_arithmetic_le_lem_4224, a₂, b₂, c₂, ζ, α, ξ, β, polynomialRingsDef_692, artin_galois_le_lem_2234, s₀, t₀, M₀, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, mvpoly_poly_eq_lem_1066, eα,
      eβ, core_arithmetic_le_lem_5014, hc, hna, hnb, h_step_hyp_14948, hsa, finrank_le_lem_260, hM⟩,
    { hX := hac, ha, hb, complexAnalyticDef_134, poly_prop_of_coeff_lem_4, matrix_det_ne_zero_of_lin_indep_lem_4, core_arithmetic_le_lem_4224 := hnc, gcd := hgcd, sum_mem_of_ideal_lem_10 := h_integral_hyp_2.trans (by gcongr)
      polynomialRingsDef_692 := ⟨h_step_hyp_46578, h_step_hyp_2830, h_step_hyp_28418⟩, artin_galois_le_lem_2234 := ⟨h_step_hyp_14066, h_step_hyp_44326, h_step_hyp_34984⟩, sc := ⟨sc₁, sc₂, sc₃⟩, val_fld_3494, val_fld_3656, ideal_norm_ideal_le_fld_2, finrank_le_fld }⟩

private theorem finrank_prop_lem_10 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : PolynomialRingsNs1704 F r) (hR : R.CoreArithmeticNs190 X)
    (val_fld_2332 : δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X)
    (h_eq_hyp_6070 : (wittSubspaceDef_410 (finrank ℚ F) r : ℝ) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ≤ AbcStatement.ht X) :
    Arithmetic2.WittSubspaceNs70.MatrixLinearNs1232 (finrank ℚ F) r δ (AbcStatement.ht X) (wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F)
        (mvpolyPolyDef_268 R) := by
  obtain ⟨core_arithmetic_eq_lem_7230, h_step_hyp_33912, hunit, h_step_hyp_47216⟩ := finrank_le_lem_116 r hr X R hR h_eq_hyp_6070
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := finrank_ne_zero_lem_14 r hr δ X R hR val_fld_2332 h_eq_hyp_6070
  exact ⟨mvpoly_poly_eq_zero_lem_152 R, ⟨hc, hm⟩, core_arithmetic_eq_lem_7230, h_step_hyp_33912, hunit, h_step_hyp_47216, hnc, hlo, hhi⟩

private theorem witt_subspace_le_lem_158 (d r : ℕ) : 5 ≤ wittSubspaceDef_410 d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold wittSubspaceDef_410 abelianHeightsDef_740
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem finrank_le_lem_300 : Arithmetic2.WittSubspaceNs70.IsFinrankLePred54 wittSubspaceDef_410 := by
  intro F _ _ d r hd hr δ x prop_fld_1244 hδ1 _ _ h_integral_hyp_2 h_eq_hyp_6070
  subst hd
  have h5 : (5 : ℝ) ≤ wittSubspaceDef_410 (finrank ℚ F) r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
    (Nat.cast_le.2 (witt_subspace_le_lem_158 _ r)).trans
      (le_mul_of_one_le_right (by positivity) (combinatorics_graph_le_lem_1950 F))
  obtain ⟨X, h_step_hyp_61424, hX1, hX, h_step_hyp_58126, val_fld_2332⟩ :=
    inf_place_finrank_exp_ne_zero_lem x δ prop_fld_1244.le hδ1 h_integral_hyp_2 (h5.trans h_eq_hyp_6070)
  obtain ⟨R, hR⟩ := witt_subspace_prop_of_inf_place_finrank_lem_2 r hr h_step_hyp_61424 hX1 hX
  exact ⟨AbcStatement.ht X, mvpolyPolyDef_268 R, h_step_hyp_58126, finrank_prop_lem_10 r hr _ X R hR val_fld_2332 (h_eq_hyp_6070.trans h_step_hyp_58126)⟩

end ExplicitBounds.WittSubspaceComplexNs
