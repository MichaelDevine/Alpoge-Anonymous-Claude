module
public import Proofs.AbelianHeights.SharpFormMatrixLinearValues

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Fintype (card)

theorem core_arithmetic_prop_lem_2696 (frame : MatrixLinearValuesNs) (types : PolynomialRingsNs1108) (convexMeasureDef_208 : AbelianHeightsSystemNs)
    (h_step_hyp_47236 : PolynomialRingsNs620) (push : PolynomialRingsNs2048) (matrix_linear_le_lem_2140 : IsLogLePred42) : IsWittSubspaceEqPred266 := by
  intro core_arithmetic_eq_lem_22456 h_step_hyp_9508 h_step_hyp_15782 core_arithmetic_eq_lem_12830 dependent 𝒢 a X L J ι κ β _ _ _ _ f v u ha h_le_hyp_13234
    h_step_hyp_33556 hbasis h_step_hyp_14332 hind h_eq_hyp_1620
  obtain ⟨hs, h_lt_hyp_154, h_le_hyp_4022, hX, m, h_finrank_le_hyp_52, h_step_hyp_58416⟩ := h_le_hyp_13234
  obtain ⟨h1, h2, h3, h4, h5⟩ := matrix_linear_le_lem_2140 a L m X J ha h_lt_hyp_154 hX h_finrank_le_hyp_52
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))) h_finrank_le_hyp_52
  have ready : 𝒢.SchemesCurvesNs180 a X L 2 :=
    ((((h_step_hyp_15782 ℚ 𝒢 a X L).2.2.2.2.2.2 (sumDef_256 a 9 * L) J ⟨hs, h_lt_hyp_154, h_le_hyp_4022, hX, m, h_finrank_le_hyp_52, h_step_hyp_58416⟩).2
      a L (sumDef_256 a 9 * L) hs h_lt_hyp_154 h_le_hyp_4022).2.1 2) (by omega)
  obtain ⟨I, P, hI, diff_det_eq_of_matrix_lem_6, h_supp_mem_hyp_54, hP⟩ :=
    frame h_step_hyp_15782 core_arithmetic_eq_lem_12830 dependent 𝒢 a X L ι κ β f v u ready h_step_hyp_33556.1 hbasis h_step_hyp_14332 hind
  have hβ : card β ≤ a := le_trans (Fintype.card_le_of_injective I hI) h_step_hyp_33556.1.1
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_23870, h_step_hyp_38466⟩ := convexMeasureDef_208 core_arithmetic_eq_lem_22456 h_step_hyp_9508 types a X (L + sumDef_256 a 2)
    (2 * (m + 1) * size (One.wittSubspaceDef_372 (2 * a + 1) a (L + sumDef_256 a 2) + sumDef_256 a 1)) J ι β
    (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 u f) I P ha h3 h_step_hyp_33556.1.1 hX matrix_eq_zero_lem_168 (fun l => (h_step_hyp_33556.1.2 l).2)
    h_step_hyp_33556.2 hI diff_det_eq_of_matrix_lem_6 hP h4 h_eq_hyp_1620
  obtain ⟨p, hp0, h_step_hyp_32876, h_step_hyp_25392⟩ := push h_step_hyp_15782 h_step_hyp_47236 𝒢 a X L
    (One.wittSubspaceDef_372 (2 * a + 1) a (L + sumDef_256 a 2)) (sumDef_256 a 9 * L) m J β (f ∘ I) H hs hβ h_lt_hyp_154
    (by omega) h1 hX (fun b => (h_step_hyp_33556.1.2 (I b)).1) h_supp_mem_hyp_54 h_ne_zero_hyp_280 h_step_hyp_23870 h_step_hyp_38466 h5
  exact h_step_hyp_58416 p hp0 h_step_hyp_32876 h_step_hyp_25392

end Arithmetic2.V.SharpForm
