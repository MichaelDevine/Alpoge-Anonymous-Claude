module

public import Proofs.ArtinGalois.ArtinGaloisNs2634ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2008SumMem1644
public import Proofs.ArtinGalois.ArtinGaloisNs2008ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2008CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs428ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3742 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 (F.u)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 (F.u ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F)) := by
  intro k
  obtain ⟨κ, cs, hs⟩ := ArtinGaloisNs2008.combinatoricsGraphDef hH
  obtain ⟨tensorKronecker, cr, hr⟩ := artin_galois_eq_zero_lem_104 (L := L) κ (k + 1)
  obtain ⟨matrix_linear_eq_zero_lem_412, co, ho⟩ := ArtinGaloisNs2008.matrix_linear_eq_zero_lem_1342 hH (tensorKronecker + 1)
  obtain ⟨cp, hp⟩ := ArtinGaloisNs2008.nat_deg_exists_lem_2 hH (tensorKronecker + 1)
  obtain ⟨cl, hl⟩ := ArtinGaloisNs2008.MatrixLinearNs108 hH (k + 1)
  refine ⟨matrix_linear_eq_zero_lem_412, cs + cr + co + cp + cl, ?_⟩
  intro E hE F hR
  obtain ⟨hy0, h_step_hyp_18182, hu0, h_nat_deg_hyp_74, hw0, hwn⟩ := hs E (hE.mono (by omega)) F
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have hb : 0 < E.g.β := E.g.val_fld_5168
  have ho' := ho E (hE.mono (by omega)) F hR
  have hp' := hp E (hE.mono (by omega)) F
  have hl' := hl E (hE.mono (by omega)) F
  have h_step_hyp_14122 : 2 * E.Z⁻¹ ≤ 1 := by
    calc 2 * E.Z⁻¹ = 2 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one h_diff_hyp]; linarith
  have h2 : 2 * (E.Z ^ (tensorKronecker + 1))⁻¹ ≤ (E.Z ^ tensorKronecker)⁻¹ := by
    have hi : 0 ≤ (E.Z ^ tensorKronecker)⁻¹ := inv_nonneg.2 (pow_nonneg h_diff_hyp.le _)
    calc 2 * (E.Z ^ (tensorKronecker + 1))⁻¹ = (E.Z ^ tensorKronecker)⁻¹ * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.Z ^ tensorKronecker)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_step_hyp_14122 hi
      _ = (E.Z ^ tensorKronecker)⁻¹ := mul_one _
  have h_step_hyp_50860 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (ArtinGaloisNs2008.u₀ F)) (E.S.zmodZmodDef (ArtinGaloisNs2008.IsClosedAbsExistsPred2 F)) - tensorLiouvilleDef_126 (ArtinGaloisNs2008.u₀ F) (ArtinGaloisNs2008.IsClosedAbsExistsPred2 F) ≤
      (E.Z ^ tensorKronecker)⁻¹ := by linarith
  have h_mem_hyp_3566 := hr E (hE.mono (by omega)) F.B (ArtinGaloisNs2008.u₀ F) (ArtinGaloisNs2008.IsClosedAbsExistsPred2 F) hy0 hu0 hw0 h_step_hyp_18182 h_nat_deg_hyp_74 hwn h_step_hyp_50860
  rw [ArtinGaloisNs2008.artin_galois_eq_lem_3616, ← ArtinGaloisNs2008.convex_measure_eq_lem_28] at h_mem_hyp_3566
  have h_sum_hyp_8 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hi : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hb.le (inv_nonneg.2 (pow_nonneg h_diff_hyp.le _))
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 = (E.g.β * (E.Z ^ k)⁻¹) * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left h_step_hyp_14122 hi
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942

end
