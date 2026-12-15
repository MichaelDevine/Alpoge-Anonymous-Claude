import Proofs.WittSubspace.FPolynomialRingsNs1980
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_le_lem_464 : WittSubspaceStruct226 := fun F _ _ => Arithmetic2.WittSubspaceNs70.discr_abs_le_lem_18 F

theorem core_arithmetic_le_lem_3004 (d r : ℕ) : (5 : ℝ) ≤ wittSubspaceDef_370 d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ wittSubspaceDef_370 d r := by
    simp only [wittSubspaceDef_370, abelianHeightsDef_740]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem core_arithmetic_le_lem_4624 (h_le_hyp_1704 : WittSubspaceStruct226) (h_step_hyp_16512 : Bounded2) (h_step_hyp_6058 : CoreArithmeticNs2822) : IsFinrankLePred54 wittSubspaceDef_370 := by
  intro F _ _ d r hd hr δ x prop_fld_1244 hδ1 _ _ val_fld_2332 h_eq_hyp_6070
  subst hd
  have hl : 1 ≤ discrLogAbsDef_6 F := h_le_hyp_1704 F
  have h5 : (5 : ℝ) ≤ wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F :=
    le_trans (core_arithmetic_le_lem_3004 _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, h_step_hyp_61424, hX1, h_mvpoly_poly_hyp_44, h_step_hyp_58126, h_eq_hyp_3916⟩ := h_step_hyp_16512 F x δ prop_fld_1244.le hδ1 val_fld_2332 (le_trans h5 h_eq_hyp_6070)
  obtain ⟨z, hz⟩ := h_step_hyp_6058 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X h_step_hyp_61424 hX1 h_mvpoly_poly_hyp_44 h_eq_hyp_3916 (le_trans h_eq_hyp_6070 h_step_hyp_58126)
  exact ⟨AbcStatement.ht X, z, h_step_hyp_58126, hz⟩

theorem core_arithmetic_eq_lem_22672 (core_arithmetic_eq_lem_21646 : PolynomialRingsNs1880) (hU : FinrankStruct44) (hL : FinrankStruct18) : FinrankStruct90 := by
  intro F _ _ r hr δ X R h_le_hyp_8554 hg h_eq_hyp_6070
  obtain ⟨core_arithmetic_eq_lem_7230, h_step_hyp_39432, hunit, h_step_hyp_47216⟩ := hU F r hr X R h_le_hyp_8554 h_eq_hyp_6070
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R h_le_hyp_8554 hg h_eq_hyp_6070
  exact ⟨core_arithmetic_eq_lem_21646 F r R, ⟨hc, hm⟩, core_arithmetic_eq_lem_7230, h_step_hyp_39432, hunit, h_step_hyp_47216, hnc, hlo, hhi⟩

theorem core_arithmetic_eq_lem_15618 (hR : MvpolyPolyCoeffStruct30) (hS : FinrankStruct90) : CoreArithmeticNs2822 := by
  intro F _ _ r hr δ X h_step_hyp_61424 hX1 h_mvpoly_poly_hyp_44 hg h_eq_hyp_6070
  obtain ⟨R, h_le_hyp_8554⟩ := hR F r hr X h_step_hyp_61424 hX1 h_mvpoly_poly_hyp_44
  exact ⟨mvpolyPolyDef_268 R, hS F r hr δ X R h_le_hyp_8554 hg h_eq_hyp_6070⟩

theorem core_arithmetic_prop_lem_2368 (h_step_hyp_63388 : IsMvpolyPolyLePred26) (hMk : InfPlaceIdealNormIdealStruct2) (h_step_hyp_23480 : InfPlaceIdealNormIdealStruct22) (h_step_hyp_31214 : IsCoprimeSeparableNatDegExistsPred)
    (hSo : IsLogCoprimeSumExistsPred) (h_step_hyp_42790 : IdealNormIdealFinrankStruct) (hHL : IsLogLePred30) (hPN : WittSubspaceStruct242) (h_step_hyp_33864 : IsNormLePred24) (core_arithmetic_eq_lem_21646 : PolynomialRingsNs1880)
    (h_step_hyp_35220 : IsWittSubspaceEqPred1098) (h_step_hyp_16512 : IsWittSubspaceEqPred1540) (h_step_hyp_11990 : IsWittSubspaceEqPred838) (hSp : IsWittSubspaceEqPred1406) (h_step_hyp_43338 : IsWittSubspaceEqPred860)
    (h_step_hyp_32830 : IsWittSubspaceEqPred254) (hSU : IsWittSubspaceEqPred732) (val_fld_5846 : IsWittSubspaceEqPred1582) : IsFinrankLePred54 wittSubspaceDef_370 :=
  core_arithmetic_le_lem_4624 core_arithmetic_le_lem_464 (h_step_hyp_16512 (h_step_hyp_35220 hHL) hPN h_step_hyp_33864)
    (core_arithmetic_eq_lem_15618 (h_step_hyp_32830 (h_step_hyp_11990 hMk h_step_hyp_23480 h_step_hyp_63388) h_step_hyp_31214 (hSp hSo hMk h_step_hyp_63388) (h_step_hyp_43338 hMk h_step_hyp_63388) h_step_hyp_42790) (core_arithmetic_eq_lem_22672 core_arithmetic_eq_lem_21646 (hSU h_step_hyp_63388) (val_fld_5846 h_step_hyp_63388)))

end Arithmetic2.F
