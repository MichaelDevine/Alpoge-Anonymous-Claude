module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564SumLe1366

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs592
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_1010 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      -(E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 w) := by
  intro κ k
  obtain ⟨c₁, h_step_hyp_23190⟩ := artin_galois_le_lem_2484 (L := L)
  refine ⟨max c₁ (k + 2 * κ + 2), ?_⟩
  intro E hE F hM w j hw1 _
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c₁ := ConvexMeasureSitesNs2.mono (le_max_left _ _) hE
  have val_fld_1674 : E.ConvexMeasureSitesNs2 (k + 2 * κ + 2) := ConvexMeasureSitesNs2.mono (le_max_right _ _) hE
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) val_fld_1674.1
  have h_eq_hyp_5914 : E.ArtinGaloisNs1154 F.m F.c F.q := (h_step_hyp_23190 E val_fld_2826 F).1 F.c (by simp) F.q (by simp)
  have core_arithmetic_prop_lem_2528 : ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m F.c :=
    ⟨h_eq_hyp_5914.1, h_eq_hyp_5914.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_eq_hyp_5914.2.2.2.1⟩
  have hU := (artin_galois_prop_lem_638 F).2.2.1
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.polynomial_rings_lt_lem_40; positivity
  have hg : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ tensorLiouvilleDef_126 (w i • F.coreArithmeticDef_926 i) (F.coreArithmeticDef_926 j) := by
    intro i
    have h0 := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_le_lem_1428 E.ℛ hc1 core_arithmetic_prop_lem_2528 core_arithmetic_prop_lem_2528 h_eq_hyp_5914.2.2.2.2 h_eq_hyp_5914.2.2.2.2 (hU i) (hU j)
    have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw1 i
    have hw0 : (0 : ℝ) ≤ w i := (w i).2
    rw [convex_measure_eq_lem_1146]
    have h1 : (w i : ℝ) * -(E.sc.e * E.sc.T ^ 2) ≤ w i * tensorLiouvilleDef_126 (F.coreArithmeticDef_926 i) (F.coreArithmeticDef_926 j) :=
      mul_le_mul_of_nonneg_left h0 hw0
    nlinarith
  have hsum : -((F.M : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 w) := by
    have h := ArtinGaloisNs1318.sum_le_lem_1366 Finset.univ (fun i => w i • F.coreArithmeticDef_926 i) (F.coreArithmeticDef_926 j)
    have hs : ∑ _i : Fin F.M, -(E.sc.e * E.sc.T ^ 2) ≤ ∑ i : Fin F.M, tensorLiouvilleDef_126 (w i • F.coreArithmeticDef_926 i) (F.coreArithmeticDef_926 j) :=
      Finset.sum_le_sum fun i _ => hg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [convex_measure_eq_lem_500]
    show _ ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun i => w i • F.coreArithmeticDef_926 i) _
    linarith
  have h_step_hyp_47216 := ArtinGaloisNs1318.artin_galois_le_lem_2882 E k κ val_fld_1674
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_lt_hyp_1880 : 0 < E.Z ^ k := by positivity
  have h_sqrt_le_hyp_14 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h_eq_hyp_322 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      calc (F.M : ℝ) ≤ E.Z ^ κ := hM
        _ = E.Z ^ κ * 1 := (mul_one _).symm
        _ ≤ E.Z ^ κ * E.Z ^ κ := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_14 (by positivity)
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right h_step_hyp_47216 h_lt_hyp_1880.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs592

end
