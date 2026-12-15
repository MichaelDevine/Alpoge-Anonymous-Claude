module

public import Proofs.ArtinGalois.ArtinGaloisNs942ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs942ConvexMeasure1572
public import Proofs.ArtinGalois.ArtinGaloisNs942ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs942MvpolyPolyEq
public import Proofs.ArtinGalois.ArtinGaloisNs942CoreArithmeticMem
public import Proofs.ArtinGalois.ArtinGaloisNs942ArtinGaloisLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs942.artin_galois_prop_lem_1148 {E : SchemesCurvesNs564 L} {m r : ℕ} {δ δ' : ℝ} {a : ConvexMeasureNs884 L} (h : E.ArtinGaloisNs1166 m r δ a)
    (hδ : δ ≤ δ') : E.ArtinGaloisNs1166 m r δ' a := by
  intro q q' _ _ X X' hq hq' hX hX' hpr
  exact le_trans (h q q' X X' hq hq' hX hX' hpr) hδ

theorem artin_galois_le_lem_1190 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 F.u) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 F.artinGaloisDef_1102) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := ArtinGaloisNs942.artin_galois_le_lem_3742 hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := ArtinGaloisNs942.convex_measure_eq_lem_5912 hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := ArtinGaloisNs942.artin_galois_le_lem_792 hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := ArtinGaloisNs942.artin_galois_le_of_exp_lem_2 hH (k + 1)
  obtain ⟨h_le_hyp_6352, h_step_hyp_20200, h₅⟩ := ArtinGaloisNs942.artin_galois_le_lem_3458 hH (k + 1)
  obtain ⟨h_step_hyp_1334, c₆, h₆⟩ := ArtinGaloisNs942.artin_galois_le_lem_2526 hH (k + 1)
  refine ⟨k₁ + k₂ + k₃ + k₄ + h_le_hyp_6352 + h_step_hyp_1334, c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆, ?_⟩
  intro E hE F hR
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_step_hyp_33862 : ∀ k₀ : ℕ, k₀ ≤ k₁ + k₂ + k₃ + k₄ + h_le_hyp_6352 + h_step_hyp_1334 → E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k₀)⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) := by
    intro k₀ hk₀
    refine ArtinGaloisNs942.artin_galois_prop_lem_1148 hR ?_
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hk₀)
  have s₁ := h₁ E (hE.mono (by omega)) F (h_step_hyp_33862 k₁ (by omega))
  have s₂ := h₂ E (hE.mono (by omega)) F (h_step_hyp_33862 k₂ (by omega))
  have s₃ := h₃ E (hE.mono (by omega)) F (h_step_hyp_33862 k₃ (by omega))
  have s₄ := h₄ E (hE.mono (by omega)) F (h_step_hyp_33862 k₄ (by omega))
  have s₅ := h₅ E (hE.mono (by omega)) F (h_step_hyp_33862 h_le_hyp_6352 (by omega))
  have s₆ := h₆ E (hE.mono (by omega)) F (h_step_hyp_33862 h_step_hyp_1334 (by omega))
  have hb : 0 < E.g.β := E.g.val_fld_5168
  have hi : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (by linarith) k)
  have h_step_hyp_14122 : E.Z⁻¹ * 6 ≤ 1 := by
    calc E.Z⁻¹ * 6 = 6 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_sum_hyp_8 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 = (E.g.β * (E.Z ^ k)⁻¹) * (E.Z⁻¹ * 6) := by
          rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left h_step_hyp_14122 (mul_pos hb hi).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
