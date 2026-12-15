module

public import Proofs.ArtinGalois.ArtinGaloisNs1214CoreArithmetic1216
public import Proofs.ConvexMeasure.ArtinGaloisNs2370ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2370ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2370ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_762 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 (E.A • coreArithmeticDef_1216 F 0)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2370.abs_le_lem_114 (L := L) hH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs2370.artin_galois_le_lem_3308 (L := L)
  refine ⟨max (max c₁ c₂) (k + 3), fun E hE F => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 (k + 3) := hE.mono (le_max_right _ _)
  have hip := h₁ E h_step_hyp_23638 F
  have hb := h₂ E h_step_hyp_29610 F
  have hg := ArtinGaloisNs2370.convex_measure_eq_lem_1864 F
  obtain ⟨hcR, hZT, -⟩ := h_eq_hyp_5152
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have he0 : 0 ≤ E.sc.e := E.sc.polynomial_rings_lt_lem_40.le
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have h_mem_hyp_3552 : E.sc.T ^ E.matrixDef_284 ≤ E.g.β := E.exp_eventually_lem_18.1.2.2.2.1
  have h_le_hyp_2972 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) h_mem_hyp_3552
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [SchemesCurvesNs564.A]
    exact Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_hyp_1938 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hγ : F.γ = (E.A : ℝ) * sumDef_634 F.m' (E.convex_measure_ne_zero_lem_166 F.v) (F.e 0) := by
    rw [hg]; field_simp
  have h_le_hyp_10282 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega)) hZT
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ (k + 3) ≤ 1 := by
    have h1 : E.sc.T ^ (k + 3) ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hcR
    have h2 : E.sc.e * E.sc.T ^ E.matrixDef_284 ≤ 1 := by
      have h_prime_mem_hyp_6 : 0 < E.sc.T ^ E.matrixDef_284 := by positivity
      calc E.sc.e * E.sc.T ^ E.matrixDef_284 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ E.matrixDef_284 :=
            mul_le_mul_of_nonneg_right he h_prime_mem_hyp_6.le
        _ = 1 := inv_mul_cancel₀ h_prime_mem_hyp_6.ne'
    exact le_trans (mul_le_mul_of_nonneg_left h1 he0) h2
  have h_eq_hyp_322 : E.Z * E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have h_lt_hyp_1880 : 0 < E.Z ^ k := by positivity
    have h3 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := pow_le_pow_left₀ (by linarith) h_le_hyp_10282 _
    rw [inv_eq_one_div, le_div_iff₀ h_lt_hyp_1880]
    calc E.Z * E.sc.e * E.sc.T ^ 2 * E.Z ^ k = E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = E.sc.e * E.sc.T ^ (k + 3) := by ring
      _ ≤ 1 := h_ideal_eq_hyp_18
  have h_sum_hyp_8 : (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2) = E.g.β * (E.Z * E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_eq_hyp_322 (by linarith)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : sumDef_634 F.m' (E.convex_measure_ne_zero_lem_166 F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2 ≤ tensorLiouvilleDef_126 F.B (coreArithmeticDef_1216 F 0) := by
    have := (abs_le.1 hip).1
    linarith
  have hmul : (E.A : ℝ) * (sumDef_634 F.m' (E.convex_measure_ne_zero_lem_166 F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2) ≤
      (E.A : ℝ) * tensorLiouvilleDef_126 F.B (coreArithmeticDef_1216 F 0) := mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 h_ne_zero_hyp_1938.le
  rw [hγ]
  nlinarith [hmul, hb, h_sum_hyp_8]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214

end
