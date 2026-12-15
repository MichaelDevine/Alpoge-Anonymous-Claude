module
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1612ConvexMeasure374
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ConvexMeasureNs1802ConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.ConvexMeasureNs534ConvexMeasureNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2
import Proofs.MatrixLinear.AnalyticZeroFreeMatrixDet34
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1394

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.ConvexMeasureNs1612

theorem convex_measure_prop_of_inj_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : towerBound → Γ} {Z : towerBound → Δ} (h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B Z))
    (D D₁ : ConvexMeasureNs2026.Data2 w.A.M K) (h_eq_hyp_986 : ∀ u, D.g u = convexMeasureDef_306 (ν u)) (h_step_hyp_13426 : ∀ u, D₁.g u = convexMeasureDef_306 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, ConvexMeasureConeNs2 Z (P u)) (hQ : ∀ u, ConvexMeasureConeNs2 B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_eq_hyp_2230 : ConvexMeasureConeNs2 Z c) (hc0 : c.integrable_integral_eq_of_tendsto_lem = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) (c ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ ε) :
    tensorLiouvilleDef_126 (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) x ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) c +
      norm_integral_eq_of_measurable_lem x * ((∑ u, δ₁ u + 14 * K)) + norm_integral_eq_of_measurable_lem c * (K * (δ₀ + 2)) +
      (norm_integral_eq_of_measurable_lem (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * K))) * ε := by
  classical
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  have hB : MatrixLinearNs1134 B := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9628 (Γ := Γ) (Φ := Δ))
  have hind : Indep B Z := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_step_hyp_11636
  choose abelianHeightsDef_526 hr0 using fun u => ConvexMeasureNs966.convex_measure_le_lem_3868 w (P u)
  choose r1 hr1 using fun u => ConvexMeasureNs966.convex_measure_le_lem_3868 w (Q u)
  set R₀ : ℕ := Finset.univ.sup abelianHeightsDef_526 with hR₀
  set R₁ : ℕ := Finset.univ.sup r1 with hR₁
  have ha : ∀ u, dist (P u) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ (P u)) ≤ 2 := fun u =>
    hr0 u R₀ (Finset.le_sup (Finset.mem_univ u))
  have hb : ∀ u, dist (Q u) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₁ (Q u)) ≤ 2 := fun u =>
    hr1 u R₁ (Finset.le_sup (Finset.mem_univ u))
  set a : Fin K → w.A.M.F := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₀ (P u) with h_step_hyp_44200
  set b : Fin K → w.A.M.F := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R₁ (Q u) with h_step_hyp_54758
  have hia : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (a u) R₀ := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R₀ _
  have hib : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (b u) R₁ := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R₁ _
  have h_step_hyp_50002 : ∀ u, ConvexMeasureNs2026.ConvexMeasureNs836 (b u ⊞₂ a u) (R₁ + R₀) := fun u => ConvexMeasureNs2026.ConvexMeasureNs836.box (hib u) (hia u)
  have matrix_eq_lem_2288 : ∀ u, ConvexMeasureConeNs2 Z (a u) := fun u => convex_measure_prop_lem_374 (hP u) R₀
  have hfb : ∀ u, ConvexMeasureConeNs2 B (b u) := fun u => convex_measure_prop_lem_374 (hQ u) R₁
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) := ⟨by simp, fun v => by simpa using sub_ne_zero.2 (hs v)⟩
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have matrix_linear_le_lem_250 : dist ((PolynomialRingsNs52.injDef_72 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_hyp_50002).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))
      ((PolynomialRingsNs52.injDef_72 hν b R₁ hib).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) ⊞₂ (PolynomialRingsNs52.injDef_72 hν a R₀ hia).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using PolynomialRingsNs52.convex_measure_eq_of_inj_lem_10 hν matrix_linear_exists_lem_288 h_step_hyp_11636 hib hia h_step_hyp_50002 hfb matrix_eq_lem_2288
  set F₁ := D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF₁
  set F := D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF
  set F₂ := (PolynomialRingsNs52.injDef_72 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_hyp_50002).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF₂
  set F' := (PolynomialRingsNs52.injDef_72 hν b R₁ hib).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF'
  set F₀ := (PolynomialRingsNs52.injDef_72 hν a R₀ hia).matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with hF₀
  set y := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := ConvexMeasureNs2026.sum_le_lem_754 D₁ (PolynomialRingsNs52.injDef_72 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_hyp_50002)
      (by rw [convex_measure_eq_of_inj_lem_2]; funext u; exact h_step_hyp_13426 u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((PolynomialRingsNs52.injDef_72 hν (fun u => b u ⊞₂ a u) (R₁ + R₀) h_step_hyp_50002).z u) ≤ δ₁ u + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ u + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (P u) (Q u) (a u) (b u)
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ u : Fin K, (δ₁ u + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = ∑ u, δ₁ u + 4 * K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_step_hyp_2356 : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := ConvexMeasureNs2026.sum_le_lem_754 (PolynomialRingsNs52.injDef_72 hν a R₀ hia) D
      (by rw [convex_measure_eq_of_inj_lem_2]; funext u; exact (h_eq_hyp_986 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((PolynomialRingsNs52.injDef_72 hν a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
      intro u
      show dist (a u) (D.z u) ≤ δ₀ + 2
      have e1 := dist_triangle (a u) (P u) (D.z u)
      have e2 := dist_comm (a u) (P u)
      have matrix_linear_eq_lem_9940 := dist_comm (P u) (D.z u)
      linarith [h0 u, ha u]
    calc dist F₀ F ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₀ + 2) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₀ + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set z₂ := F' ⊞₂ F₀ with hz₂
  have hz : dist F₁ z₂ ≤ (∑ u, δ₁ u + 14 * K) := by
    linarith [dist_triangle F₁ F₂ z₂]
  have h_step_hyp_24218 : ConvexMeasureConeNs2 B F' := convex_measure_prop_of_inj_lem_32 hν b R₁ hib hfb hp0
  have h_step_hyp_49872 : ConvexMeasureConeNs2 Z F₀ := convex_measure_prop_of_inj_lem_32 hν a R₀ hia matrix_eq_lem_2288 hp0
  have hy0 : y.integrable_integral_eq_of_tendsto_lem = 0 := by simpa using ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) 1 B hB
  have hfy : ConvexMeasureConeNs2 B y := by simpa using ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_lem_5764 (w := w) 1 B hB
  have hN := convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) hind (x := F'.matrix_linear_eq_lem_3254) (x' := y) (y := F₀.matrix_linear_eq_lem_3254) (y' := c)
    (convex_measure_eq_lem_3976 (FilteredRingGrading.convex_measure_eq_zero_lem_532 hm F')) (convex_measure_eq_lem_3976 hy0)
    (convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, hy0]; ring)) (convex_measure_eq_lem_5590 h_step_hyp_24218) hfy (convex_measure_eq_lem_5590 h_step_hyp_49872) h_eq_hyp_2230
  have h_mem_hyp_3636 : (F' ⊞₂ F₀).matrix_linear_eq_lem_3254 = F'.matrix_linear_eq_lem_3254 ⊞₂ F₀.matrix_linear_eq_lem_3254 := by
    show (F' ⊞₂ F₀).convex_measure_eq_lem_126 (-(F' ⊞₂ F₀).integrable_integral_eq_of_tendsto_lem) = F'.convex_measure_eq_lem_126 (-F'.integrable_integral_eq_of_tendsto_lem) ⊞₂ F₀.convex_measure_eq_lem_126 (-F₀.integrable_integral_eq_of_tendsto_lem)
    rw [FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090 F' (F₀.convex_measure_eq_lem_126 _), FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090 F₀ F',
      FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062]
    congr 1
    ring
  have h_step_hyp_59008 : (y ⊞₂ c).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy0, hc0]; ring
  have h4 : tensorLiouvilleDef_126 z₂ (c ⊞₂ y) = tensorLiouvilleDef_126 F₀ c + tensorLiouvilleDef_126 F' y := by
    have e1 : tensorLiouvilleDef_126 z₂ (c ⊞₂ y) = tensorLiouvilleDef_126 z₂.matrix_linear_eq_lem_3254 (y ⊞₂ c) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 c y]
      show tensorLiouvilleDef_126 z₂ (y ⊞₂ c) = tensorLiouvilleDef_126 (z₂.convex_measure_eq_lem_126 (-z₂.integrable_integral_eq_of_tendsto_lem)) (y ⊞₂ c)
      rw [FilteredRingGrading.convex_measure_eq_lem_1172, h_step_hyp_59008]; ring
    have e2 : tensorLiouvilleDef_126 F'.matrix_linear_eq_lem_3254 y = tensorLiouvilleDef_126 F' y := by
      show tensorLiouvilleDef_126 (F'.convex_measure_eq_lem_126 (-F'.integrable_integral_eq_of_tendsto_lem)) y = tensorLiouvilleDef_126 F' y
      rw [FilteredRingGrading.convex_measure_eq_lem_1172, hy0]; ring
    have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 F₀.matrix_linear_eq_lem_3254 c = tensorLiouvilleDef_126 F₀ c := by
      show tensorLiouvilleDef_126 (F₀.convex_measure_eq_lem_126 (-F₀.integrable_integral_eq_of_tendsto_lem)) c = tensorLiouvilleDef_126 F₀ c
      rw [FilteredRingGrading.convex_measure_eq_lem_1172, hc0]; ring
    rw [e1, hz₂, h_mem_hyp_3636, hN.2.1, e2, matrix_linear_eq_lem_9940]; ring
  have h5 : tensorLiouvilleDef_126 F' y + tensorLiouvilleDef_126 F₀ y ≤ tensorLiouvilleDef_126 z₂ y := by
    have e := CoreArithmeticNs3666.convex_measure_le_lem_3684 y F' F₀
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 y F', CoreArithmeticNs3666.convex_measure_eq_lem_500 y F₀, CoreArithmeticNs3666.convex_measure_eq_lem_500 y] at e
    exact e
  have core_arithmetic_eq_lem_23628 : tensorLiouvilleDef_126 F₀ y = 0 := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) hind.symm h_step_hyp_49872).2
  have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 z₂ x y
  have h3 : tensorLiouvilleDef_126 z₂ (x ⊞₂ y) ≤ tensorLiouvilleDef_126 z₂ (c ⊞₂ y) + norm_integral_eq_of_measurable_lem z₂ * ε := by
    have e := CoreArithmeticNs3666.abs_le_lem_896 z₂ (x ⊞₂ y) (c ⊞₂ y)
    have e' := mul_le_mul_of_nonneg_left hε (convex_measure_eq_zero_lem_728 z₂)
    linarith [le_abs_self (tensorLiouvilleDef_126 z₂ (x ⊞₂ y) - tensorLiouvilleDef_126 z₂ (c ⊞₂ y))]
  have h_eq_hyp_8490 : tensorLiouvilleDef_126 F₁ x ≤ tensorLiouvilleDef_126 z₂ x + norm_integral_eq_of_measurable_lem x * ((∑ u, δ₁ u + 14 * K)) := by
    have e := CoreArithmeticNs3666.abs_le_lem_896 x F₁ z₂
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 x F₁, CoreArithmeticNs3666.convex_measure_eq_lem_500 x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (convex_measure_eq_zero_lem_728 x)
    linarith [le_abs_self (tensorLiouvilleDef_126 F₁ x - tensorLiouvilleDef_126 z₂ x)]
  have h7 : tensorLiouvilleDef_126 F₀ c ≤ tensorLiouvilleDef_126 F c + norm_integral_eq_of_measurable_lem c * (K * (δ₀ + 2)) := by
    have e := CoreArithmeticNs3666.abs_le_lem_896 c F₀ F
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 c F₀, CoreArithmeticNs3666.convex_measure_eq_lem_500 c F] at e
    have e' := mul_le_mul_of_nonneg_left h_step_hyp_2356 (convex_measure_eq_zero_lem_728 c)
    linarith [le_abs_self (tensorLiouvilleDef_126 F₀ c - tensorLiouvilleDef_126 F c)]
  have h_dvd_hyp_98 : norm_integral_eq_of_measurable_lem z₂ ≤ norm_integral_eq_of_measurable_lem F₁ + ((∑ u, δ₁ u + 14 * K)) := by
    have e := Chain2.combinatorics_graph_le_lem_1850 z₂ F₁
    rw [dist_comm] at e
    linarith
  have h_eq_hyp_32 := mul_le_mul_of_nonneg_right h_dvd_hyp_98 hε0
  linarith


theorem convex_measure_prop_lem_646 {k K a ε σ' T e₀ M Θ c IsCombinatoricsGraphLePred60 h_step_hyp_52440 S sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (h_step_hyp_25766 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (h_le_hyp_13836 : 0 ≤ M * Θ ^ 2) (h_le_hyp_14114 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (val_fld_802 : D ≤ 5) (h_le_hyp_15142 : 0 ≤ IsCombinatoricsGraphLePred60) (hnx : IsCombinatoricsGraphLePred60 ≤ a + ε) (hS : S ≤ K + D * k * σ' * ε)
    (h_ne_zero_hyp_980 : h_step_hyp_52440 ≤ S + 3 * k * σ' * T) :
    IsCombinatoricsGraphLePred60 * (S + 14 * K) + a * (K * (e₀ + 2)) + (h_step_hyp_52440 + (S + 14 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have h_le_hyp_11494 : 0 ≤ σ' := by linarith
  have val_fld_2864 : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have h_eq_hyp_1910 : IsCombinatoricsGraphLePred60 * (S + 14 * K) ≤ IsCombinatoricsGraphLePred60 * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_15142
  have h_eq_hyp_6886 : IsCombinatoricsGraphLePred60 * (15 * K + D * (k * σ' * ε)) ≤ (a + ε) * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_right hnx (by positivity)
  have f1 : D * (k * σ' * ε) * a ≤ 5 * (k * σ' * ε) * T :=
    mul_le_mul (mul_le_mul_of_nonneg_right val_fld_802 hP) h_step_hyp_25766 ha0 (by positivity)
  have f2 : D * (k * σ' * ε) * ε ≤ 5 * (k * σ' * ε) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right val_fld_802 hP) prop_fld_734 hε0 (by positivity)
  have linear_recurrence_eq_lem_228 : K * ε ≤ 2 * k * σ' * ε := by
    have h1 : K * ε ≤ 2 * k * ε := mul_le_mul_of_nonneg_right hK2 hε0
    have h2 : 2 * k * ε * 1 ≤ 2 * k * ε * σ' := mul_le_mul_of_nonneg_left hσ (by positivity)
    linarith
  have linear_recurrence_eq_lem_836 : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have linear_recurrence_eq_lem_360 : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have linear_recurrence_iff_lem_14 : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 core_arithmetic_exists_lem_758
  have matrix_linear_eq_zero_lem_944 : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have core_arithmetic_eq_lem_2278 : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have core_arithmetic_eq_lem_20046 : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have complex_analytic_eq_lem_314 : k * σ' * ε * (8 * T + 77) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have h_step_hyp_35508 : h_step_hyp_52440 * ε ≤ (S + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right h_ne_zero_hyp_980 hε0
  have h_eq_hyp_8740 : S * ε ≤ (K + D * k * σ' * ε) * ε := mul_le_mul_of_nonneg_right hS hε0
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_13836
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  have h_le_hyp_8760 : 0 ≤ k * σ' * ε * T ^ 2 := by positivity
  linarith [h_eq_hyp_1910, h_eq_hyp_6886, f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278, core_arithmetic_eq_lem_20046, complex_analytic_eq_lem_314, h_step_hyp_35508, h_eq_hyp_8740]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1394
