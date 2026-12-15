module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureDvd
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinearLin
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
open AnalyticZeroFree.Cone.ConvexMeasureNs2132

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem convex_measure_prop_of_measurable_card_lem_2 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (core_arithmetic_eq_lem_22782 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (matrix_linear_mem_lem_1702 : ∀ μ ∈ U, t ≤ r μ) :
    m * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p r) (artinGaloisDef_1432 U) + t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n r) L) (zmodDef_20 S n N U m E₁ E₂) := by
  exact convex_measure_prop_of_measurable_card_lem_40 S hW hU hUI hlo h_subset_hyp_240 hm hk hE core_arithmetic_eq_lem_15176 hF hr core_arithmetic_eq_lem_22782 ht matrix_linear_mem_lem_1702

theorem convex_measure_prop_of_measurable_card_lem_28 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (h_le_hyp_3642 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    matrixMatrixDef_4 p n a (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) +
        θ * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L') (zmodDef_20 S n N U m E₁ E₂) := by
  classical
  set ξ := zmodDef_20 S n N U m E₁ E₂ with h_step_hyp_45016
  set κ := primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) with h_step_hyp_31482
  set Φ := fun w => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w with h_step_hyp_9482
  set u := zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with h_step_hyp_42056
  set IsCombinatoricsGraphLtPred14 := primeZmodDef_20 S n (fun i μ => a i μ - θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ) L ⊞₂
    primeZmodDef_20 S n (fun i μ => c i μ - θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ) L' with h_step_hyp_54656
  set G := matrixMatrixDef_4 p n a (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) with h_step_hyp_17858
  have h_le_hyp_1950 : 0 < N.card := by omega
  have val_fld_4070 : (0 : ℝ) < N.card := by exact_mod_cast h_le_hyp_1950
  have hε0 : (0 : ℝ) < (N.card : ℝ)⁻¹ := inv_pos.mpr val_fld_4070
  have prop_fld_734 : (N.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have h_le_hyp_5262 : 0 ≤ κ := by
    rw [h_step_hyp_31482]
    exact integral_nonneg fun μ => by positivity
  have hsplit := convex_measure_le_of_measurable_lem_52 S hW hU hUI hm hk hE hF ha hc hac hθ h_le_hyp_3642
  have prod_prop_lem := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := ξ) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z := θ • Φ v) (z' := IsCombinatoricsGraphLtPred14)
  have hlip := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (ξ := ξ) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z := θ • u) (z' := θ • Φ v)
  have h_step_hyp_26934 := convex_measure_le_of_measurable_card_lem_2 S hW hU hUI hm hk hE core_arithmetic_eq_lem_15176 θ hθ
  have hgen := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE IsCombinatoricsGraphLtPred14
  have h_step_hyp_16176 := card_eq_of_measurable_lem_10 S hW hU hUI hm hk hE
  have h_le_hyp_3200 := card_le_of_measurable_lem S hW hU hUI hm hk hE v
  have hdist : dist (θ • u) (θ • Φ v) ≤ θ * (2 * (N.card : ℝ)⁻¹ * √κ) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left h_le_hyp_3200 θ.2
  have hsum : (N.card : ℝ) * (G - 2 * θ * m * κ) ≤ ∑ w ∈ N, tensorLiouvilleDef_126 IsCombinatoricsGraphLtPred14 (Φ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => tensorLiouvilleDef_126 IsCombinatoricsGraphLtPred14 (Φ w)) (G - 2 * θ * m * κ)
      (fun w hw => convex_measure_prop_of_measurable_card_lem_8 S hW hU hUI hm hk hE hF ha hc hac hθ h_le_hyp_3642 (fun h => core_arithmetic_eq_lem_15176 (h ▸ hw)))
    simpa [nsmul_eq_mul] using h
  have h_step_hyp_46490 : G - 2 * θ * m * κ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ IsCombinatoricsGraphLtPred14) ξ := by
    have : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * (G - 2 * θ * m * κ)) ≤ (N.card : ℝ)⁻¹ * ∑ w ∈ N, tensorLiouvilleDef_126 IsCombinatoricsGraphLtPred14 (Φ w) :=
      mul_le_mul_of_nonneg_left hsum hε0.le
    rw [← mul_assoc, inv_mul_cancel₀ val_fld_4070.ne', one_mul] at this
    exact this.trans hgen
  set r := norm_integral_eq_of_measurable_lem ξ with h_step_hyp_22344
  have hr0 : 0 ≤ r := dist_nonneg
  set s := √κ with h_step_hyp_2560
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = κ := Real.sq_sqrt h_le_hyp_5262
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  set ε := (N.card : ℝ)⁻¹ with h_step_hyp_16728
  have hX : (2 * m + 1 - 2 * ε + 2 * ε ^ 2) ≤ ((n : ℝ) + ε) ^ 2 := by nlinarith
  have hr : r ≤ ((n : ℝ) + ε) * s := by
    have h2 : r ^ 2 ≤ (((n : ℝ) + ε) * s) ^ 2 := by
      rw [h_step_hyp_16176, mul_pow, hss]
      exact mul_le_mul_of_nonneg_right hX h_le_hyp_5262
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hr0, Real.sqrt_sq (mul_nonneg (by positivity) hs0)] at h3
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  have h_eq_hyp_1326 : G + θ * κ * (1 - (2 * n + 2) * ε) ≤
      θ * r ^ 2 - θ * (2 * ε * s) * r + (G - 2 * θ * m * κ) := by
    rw [h_step_hyp_16176]
    have key : (θ : ℝ) * (2 * ε * s) * (((n : ℝ) + ε) * s) = θ * κ * (2 * ε * n + 2 * ε ^ 2) := by
      rw [← hss]; ring
    have : θ * (2 * ε * s) * r ≤ θ * (2 * ε * s) * (((n : ℝ) + ε) * s) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg h_ne_zero_hyp_2022 (mul_nonneg (mul_nonneg (by norm_num) hε0.le) hs0))
    linarith [key, this]
  rw [hsplit]
  have hdr := mul_le_mul_of_nonneg_right hdist hr0
  linarith [prod_prop_lem, hlip, h_step_hyp_26934, h_step_hyp_46490, h_eq_hyp_1326, hdr]

end AnalyticZeroFree.Cone
