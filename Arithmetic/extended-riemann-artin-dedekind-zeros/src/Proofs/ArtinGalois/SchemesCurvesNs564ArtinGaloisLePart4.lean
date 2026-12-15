module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGaloisLePart5
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGaloisLePart4
public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGaloisLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1548 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q F.X)) + (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.artinGaloisDef_1116 ^ 2 -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.artinGaloisDef_1474 j) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1414.artin_galois_le_lem_2670 hH κ (k + 1)
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs1414.artin_galois_le_lem_1284 hH κ (k + 1)
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs1414.artin_galois_le_lem_74 hH κ (k + 1)
  obtain ⟨c₄, h₄⟩ := ArtinGaloisNs1414.artin_galois_le_lem_450 hH κ (k + 1)
  obtain ⟨h_step_hyp_20200, h₅⟩ := ArtinGaloisNs1414.artin_galois_le_lem_3388 hH κ (k + 1)
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ h_step_hyp_20200))), ?_⟩
  intro E hE F hM j
  have hU := ArtinGaloisNs1414.artin_galois_eq_lem_3320 F j
  have e₁ := h₁ E (hE.mono (by omega)) F hM j
  have e₂ := h₂ E (hE.mono (by omega)) F hM j
  have e₃ := h₃ E (hE.mono (by omega)) F hM _ hU
  have e₄ := h₄ E (hE.mono (by omega)) F hM _ hU
  have e₅ := h₅ E (hE.mono (by omega)) F hM
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82
  have h_eq_hyp_322 : 5 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_lt_hyp_1880 : (0 : ℝ) < E.Z ^ k := pow_pos h_diff_hyp k
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    have h5 : 5 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff_hyp]
      linarith [E.prop_fld_1142]
    calc (E.Z ^ k)⁻¹ * (5 * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr h_lt_hyp_1880.le)
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hβ : E.g.β * (5 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left h_eq_hyp_322 E.g.val_fld_5168.le
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
