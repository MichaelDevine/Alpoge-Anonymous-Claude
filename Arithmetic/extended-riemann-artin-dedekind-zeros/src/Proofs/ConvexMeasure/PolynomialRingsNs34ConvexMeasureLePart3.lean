module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs1720SqrtLe60
public import Proofs.ConvexMeasure.ConvexMeasureNs1720ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1720ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1720ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1720ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1720ConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem convex_measure_le_lem_2718 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      (∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
        dist ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
            IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
          ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : towerBound → Box N, MatrixLinearNs1134 Z →
        |norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ^ 2 - sumDef_196 sc.n st| ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : towerBound → Box N, MatrixLinearNs1134 Z → ∀ B : WittSubspaceNs122, B.Is Z → norm_integral_eq_of_measurable_lem (B.top w.A.toConvexMeasureNs210) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, IsPrimeSumIntegralNeZeroPred sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          tensorLiouvilleDef_126 ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)) ∧
      (∀ Z : towerBound → Box N, MatrixLinearNs1134 Z →
        w.ConvexMeasureNs14 ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹) ∧
      (∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], ConvexMeasureNs1776 c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.ConvexMeasureNs1206 sc (Q' α) (st α),
          PolynomialRingsNs52.MatrixLinearExpansionNs (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N)
            (matrixLinearDef_1364 e (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) u N) (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c1, h1⟩ := ConvexMeasureNs1720.convex_measure_le_lem_2392 hS c₁
  obtain ⟨c2, h2⟩ := ConvexMeasureNs1720.convex_measure_le_lem_3784 hS c₁
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := ConvexMeasureNs1720.convex_measure_le_lem_1666 hS c₁
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := ConvexMeasureNs1720.convex_measure_le_lem_1966 hS c₁
  obtain ⟨combinatoricsGraphDef_290, h5⟩ := ConvexMeasureNs1720.convex_measure_le_lem_3140 hS c₁
  refine ⟨max c1 (max c2 (max matrix_linear_eq_lem_12938 (max combinatoricsGraphDef_634 combinatoricsGraphDef_290))), ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu
  exact ⟨h1 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h2 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h3 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h4 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h5 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu⟩

theorem ConvexMeasureNs1776.mono {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 c' sc g)
    {Pl h_step_hyp_49496 σ : Type} [Fintype σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    {H : ℝ} (h : ConvexMeasureNs1776 c' sc g e st m l L q₀ N Q H) : ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hR.2.2.2.1
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ val_fld_5822 hcc
  have h_exists_hyp_204 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_le_hyp_5008 hcc
  have hH : 0 ≤ H := le_trans zero_le_one h.convex_measure_eq_zero_lem_708
  refine { h with
    convex_measure_le_lem_1188 := fun α => le_trans (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (by positivity)) (h.convex_measure_le_lem_1188 α)
    prop_fld_278 := fun α => le_trans (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (Nat.cast_nonneg _)) (h.prop_fld_278 α)
    prop_fld_720 := fun α => ?_
    val_fld_5682 := fun π => le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_exists_hyp_204 hH) zero_le_one) (Nat.cast_nonneg _)) (h.val_fld_5682 π) }
  rcases le_total 0 (sc.Y ^ sc.n) with hY | hY
  · exact le_trans (mul_le_mul_of_nonneg_left h_exists_hyp_204 hY) (h.prop_fld_720 α)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (pow_nonneg (le_trans zero_le_one h_le_hyp_5008) _))
      (Nat.cast_nonneg _)

theorem convex_measure_le_lem_3980 (hS : IsExpGaloisExistsPred) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, ZmodLogZmodStruct w sc (N α) (st α)) (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 →
      IsConvexMeasureLePred28 e N (|u| * CoreArithmeticNs2996) 1 →
      PolynomialRingsNs52.MatrixLinearExpansionNs (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N) (IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + 10 / sc.T)) := by
  obtain ⟨c₀, h₀⟩ := ConvexMeasureNs1720.convex_measure_le_lem_2108 hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hR.2.2.2.1
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact h₀ w sc g (ConvexMeasureNs326.mono hc hR) ((pow_le_pow_right₀ h_le_hyp_5008 hc).trans hG) e st m l L q₀ N Q H
    (hC.mono hc hR)

end ArtinDedekindLSeries.PolynomialRingsNs34
