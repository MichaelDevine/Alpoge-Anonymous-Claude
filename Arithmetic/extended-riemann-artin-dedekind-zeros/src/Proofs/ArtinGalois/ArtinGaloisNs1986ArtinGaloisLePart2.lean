module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois76
public import Proofs.ArtinGalois.ArtinGaloisNs2634ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs3168ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs3168ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1676 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 F.polyMatrixProdDef) + E.S.b (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.nu_2 F.polyMatrixProdDef) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (F.B ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.nu_2 F.polyMatrixProdDef) := by
  intro k
  obtain ⟨sumDef_80, cs, hs⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.artin_galois_eq_zero_lem_784 (L := L) 6 k
  obtain ⟨matrix_linear_eq_zero_lem_412, co, ho⟩ := ArtinGaloisNs3168.artin_galois_le_lem_1560 (L := L) (sumDef_80 + 1)
  obtain ⟨cn, hn⟩ := ArtinGaloisNs3168.artin_galois_eq_zero_lem_760 (L := L)
  refine ⟨matrix_linear_eq_zero_lem_412, max (max cs co) (max cn (sumDef_80 + 4)), fun E hE F hR => ?_⟩
  have h_step_hyp_53932 : E.ConvexMeasureSitesNs2 cs := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_57148 : E.ConvexMeasureSitesNs2 co := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_le_hyp_810 : E.ConvexMeasureSitesNs2 cn := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc : sumDef_80 + 4 ≤ max (max cs co) (max cn (sumDef_80 + 4)) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨val_fld_3706, h_le_hyp_1628, h_mem_hyp_500, hVn, hd, hip⟩ := hn E h_le_hyp_810 F
  have matrix_eq_of_mvpoly_poly_lem_14 := ho E h_step_hyp_57148 F hR
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have val_fld_588 : 1 ≤ E.Z := by linarith
  have hcR : sumDef_80 + 4 ≤ E.matrixDef_284 := hc.trans hE.1
  have hZT : E.Z ^ (sumDef_80 + 4) ≤ E.sc.T := (pow_le_pow_right₀ val_fld_588 hc).trans hE.2.1
  have val_fld_5822 : 1 ≤ E.sc.T := (one_le_pow₀ val_fld_588).trans hZT
  have val_fld_2864 : 0 < E.sc.T := by linarith
  have h_step_hyp_55652 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have h_ne_zero_hyp_1696 : 0 < E.g.β := lt_of_lt_of_le (pow_pos val_fld_2864 _) h_step_hyp_55652
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (sumDef_80 + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg val_fld_2864.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos val_fld_2864 3) (pow_le_pow_right₀ val_fld_5822 (by omega)))
            (pow_nonneg val_fld_2864.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (sumDef_80 + 4))⁻¹ := inv_anti₀ (pow_pos h_diff_hyp _) hZT
      _ ≤ (E.Z ^ (sumDef_80 + 1))⁻¹ := inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ val_fld_588 (by omega))
  have hε : tensorLiouvilleDef_126 (E.S.zmodZmodDef F.B) (E.S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V)) - tensorLiouvilleDef_126 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) ≤ (E.Z ^ sumDef_80)⁻¹ := by
    have h2 : 2 * (E.Z ^ (sumDef_80 + 1))⁻¹ ≤ (E.Z ^ sumDef_80)⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
      have : 2 * E.Z⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h_diff_hyp]; linarith
      calc (E.Z ^ sumDef_80)⁻¹ * (2 * E.Z⁻¹) ≤ (E.Z ^ sumDef_80)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 (pow_nonneg h_diff_hyp.le _))
        _ = (E.Z ^ sumDef_80)⁻¹ := mul_one _
    linarith
  have hvol : E.S.convex_measure_eq_lem_7024 (E.S.nu_2 F.polyMatrixProdDef) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 F.polyMatrixProdDef F.polyMatrixProdDef).2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)
  have hdist : dist (E.S.nu_2 F.polyMatrixProdDef) Chain2.o ≤ E.A * E.Z ^ 6 := by
    rw [hA]
    calc dist (E.S.nu_2 F.polyMatrixProdDef) Chain2.o ≤ E.g.β * E.Z ^ 6 := hd
      _ ≤ E.g.β * E.Z * E.Z ^ 6 := by
          have : E.g.β * E.Z ^ 6 ≤ E.g.β * E.Z ^ 6 * E.Z :=
            le_mul_of_one_le_right (mul_nonneg h_ne_zero_hyp_1696.le (pow_nonneg h_diff_hyp.le _)) val_fld_588
          linarith [show E.g.β * E.Z ^ 6 * E.Z = E.g.β * E.Z * E.Z ^ 6 by ring]
  have h_eq_hyp_5020 : norm_integral_eq_of_measurable_lem F.B ≤ E.Z ^ 6 := h_le_hyp_1628.trans (le_self_pow₀ val_fld_588 (by norm_num))
  have h_step_hyp_42836 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) ≤ E.Z ^ 6 :=
    hVn.trans (pow_le_pow_right₀ val_fld_588 (by norm_num))
  exact hs E h_step_hyp_53932 F.B (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V) (E.S.nu_2 F.polyMatrixProdDef) val_fld_3706 h_mem_hyp_500 h_eq_hyp_5020 h_step_hyp_42836 hε hvol hdist

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1986

end
