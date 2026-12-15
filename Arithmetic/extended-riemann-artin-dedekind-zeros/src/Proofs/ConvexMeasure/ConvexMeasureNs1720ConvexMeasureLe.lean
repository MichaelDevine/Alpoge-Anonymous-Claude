module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs1720SqrtLe60
public import Proofs.ConvexMeasure.ConvexMeasureNs1796LogSumEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_1666 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : towerBound → Box N, MatrixLinearNs1134 Z → ∀ B : WittSubspaceNs122, B.Is Z → norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, IsPrimeSumIntegralNeZeroPred sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          tensorLiouvilleDef_126 ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
  obtain ⟨IsCoreArithmeticLtPred24, hb⟩ := convex_measure_le_lem_2392 hS (c₁ + 2)
  refine ⟨max IsCoreArithmeticLtPred24 (c₁ + 6), ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z IsConvexMeasureExistsPred82 B h_step_hyp_11636 _hB
  have hchain := ConvexMeasureNs1796.convex_measure_prop_lem_960 e st N Q J u Z IsConvexMeasureExistsPred82 B h_step_hyp_11636
    (fun B' hP => hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP)
    (fun B' hB' => ConvexMeasureNs1796.convex_measure_le_lem_3030 hC IsConvexMeasureExistsPred82 hB')
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have hcard := ConvexMeasureNs1796.card_le_lem_164 hC
  set P : ℝ := sc.T ^ c₁ with h_step_hyp_50862
  have hP : 0 < P := by positivity
  have deriv_coeff_nat_deg_le_lem_6 : P * sc.T ^ 6 ≤ sc.T ^ c := by
    rw [h_step_hyp_50862, ← pow_add]
    exact pow_le_pow_right₀ val_fld_5822 (le_of_max_le_right hc)
  have h_mem_hyp_4246 : sc.e * (P * sc.T ^ 6) ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    calc sc.e * (P * sc.T ^ 6) ≤ sc.e * sc.T ^ c := mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 he0.le
      _ ≤ (sc.T ^ c)⁻¹ * sc.T ^ c := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hA : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) ≤ 1 := by
    have h_le_hyp_11280 : (Fintype.card σ : ℝ) * 100 ≤ sc.T * sc.T := mul_le_mul hcard hT (by norm_num) val_fld_2864.le
    have hnn : 0 ≤ sc.e * sc.T ^ 2 * (P * sc.T ^ 2) := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2)
        = ((Fintype.card σ : ℝ) * 100) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := by ring
      _ ≤ (sc.T * sc.T) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := mul_le_mul_of_nonneg_right h_le_hyp_11280 hnn
      _ = sc.e * (P * sc.T ^ 6) := by ring
      _ ≤ 1 := h_mem_hyp_4246
  have hA' : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) ≤ (2 * P)⁻¹ := by
    rw [show (2 * P)⁻¹ = 1 / (2 * P) by ring, le_div_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hnn : 0 ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (2 * P)
        = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * 2 := by ring
      _ ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 hnn
      _ = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) := by ring
      _ ≤ 1 := hA
  have hB' : sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ (2 * P)⁻¹ := by
    have h_step_hyp_15638 : sc.T ^ (c₁ + 2) = P * sc.T ^ 2 := by rw [h_step_hyp_50862, pow_add]
    rw [h_step_hyp_15638, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 : (2 * P)⁻¹ * (P * sc.T ^ 2) = sc.T ^ 2 / 2 := by field_simp <;> ring
    rw [h3]
    nlinarith
  have hsum : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) + sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ P⁻¹ := by
    have h4 : (2 * P)⁻¹ + (2 * P)⁻¹ = P⁻¹ := by field_simp <;> ring
    linarith
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720
