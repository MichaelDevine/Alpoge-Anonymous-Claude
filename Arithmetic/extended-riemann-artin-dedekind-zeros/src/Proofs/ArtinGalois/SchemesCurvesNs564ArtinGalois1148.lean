module

public import Proofs.ArtinGalois.ArtinGaloisNs1986ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs1986ArtinGalois2670
public import Proofs.ArtinGalois.ArtinGaloisNs1986ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1986ArtinGalois2112
public import Proofs.ArtinGalois.ArtinGaloisNs1986ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1148 {E : SchemesCurvesNs564 L} {m r : ℕ} {δ δ' : ℝ} {a : ConvexMeasureNs884 L} (h : E.ArtinGaloisNs1166 m r δ a) (hδ : δ ≤ δ') :
    E.ArtinGaloisNs1166 m r δ' a := by
  intro q q' _ _ X X' h1 h2 h3 h4 h5
  exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ

theorem artin_galois_le_lem_2742 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 F.polyMatrixProdDef) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.IsCoreArithmeticPropPred2 (E.S.nu_2 (E.prodDef_2 F.σ F.r F.X.IsAbsLePred26)) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := ArtinGaloisNs1986.artin_galois_le_lem_1676 hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := ArtinGaloisNs1986.artin_galois_le_lem_1214 hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := ArtinGaloisNs1986.artin_galois_le_lem_630 hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := ArtinGaloisNs1986.artin_galois_le_lem_840 hH (k + 1)
  obtain ⟨h_le_hyp_6352, h_step_hyp_20200, h₅⟩ := ArtinGaloisNs1986.artin_galois_le_lem_3660 hH (k + 1)
  refine ⟨max k₁ (max k₂ (max k₃ (max k₄ h_le_hyp_6352))), max c₁ (max c₂ (max c₃ (max c₄ h_step_hyp_20200))), ?_⟩
  intro E hE F hR
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82
  have h_step_hyp_33862 : ∀ j, j ≤ max k₁ (max k₂ (max k₃ (max k₄ h_le_hyp_6352))) → E.ArtinGaloisNs1166 F.m F.r (E.Z ^ j)⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) :=
    fun j hj => artin_galois_prop_lem_1148 hR (inv_anti₀ (pow_pos h_diff_hyp _) (pow_le_pow_right₀ IsConvexMeasureExistsPred82 hj))
  have e₁ := h₁ E (hE.mono (by omega)) F (h_step_hyp_33862 k₁ (by omega))
  have e₂ := h₂ E (hE.mono (by omega)) F (h_step_hyp_33862 k₂ (by omega))
  have e₃ := h₃ E (hE.mono (by omega)) F (h_step_hyp_33862 k₃ (by omega))
  have e₄ := h₄ E (hE.mono (by omega)) F (h_step_hyp_33862 k₄ (by omega))
  have e₅ := h₅ E (hE.mono (by omega)) F (h_step_hyp_33862 h_le_hyp_6352 (by omega))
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
