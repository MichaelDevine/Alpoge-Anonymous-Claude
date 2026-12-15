module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.ConvexMeasureNs300ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1856IntegralLe142
public import Proofs.ConvexMeasure.ConvexMeasureNs1120SumLe944
public import Proofs.ConvexMeasure.ConvexMeasureNs1612ConvexMeasureEq
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs196

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_prop_lem_592 {k K a ε σ' T e₀ M Θ c IsCombinatoricsGraphLePred60 h_step_hyp_52440 δ₁ sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (h_step_hyp_25766 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (h_le_hyp_13836 : 0 ≤ M * Θ ^ 2) (h_le_hyp_14114 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (h_step_hyp_27566 : D ≤ T) (hnx : IsCombinatoricsGraphLePred60 ≤ a + ε) (hδ : δ₁ = 1 + D * σ' * ε)
    (h_ne_zero_hyp_980 : h_step_hyp_52440 ≤ K * δ₁ + 3 * k * σ' * T) :
    IsCombinatoricsGraphLePred60 * (K * (δ₁ + 4) + 10 * K) + a * (K * (e₀ + 2)) + (h_step_hyp_52440 + (K * (δ₁ + 4) + 10 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  subst hδ
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have h_le_hyp_11494 : 0 ≤ σ' := by linarith
  have val_fld_2864 : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have hW : 0 ≤ K * (1 + D * σ' * ε + 4) + 10 * K := by positivity
  have linear_recurrence_eq_lem_96 : IsCombinatoricsGraphLePred60 * (K * (1 + D * σ' * ε + 4) + 10 * K) ≤ (a + ε) * (K * (1 + D * σ' * ε + 4) + 10 * K) :=
    mul_le_mul_of_nonneg_right hnx hW
  have g1 : K * D * a ≤ 2 * k * T * T :=
    mul_le_mul (mul_le_mul hK2 h_step_hyp_27566 hD0 (by positivity)) h_step_hyp_25766 ha0 (by positivity)
  have f1 : K * D * a * (σ' * ε) ≤ 2 * k * T * T * (σ' * ε) := mul_le_mul_of_nonneg_right g1 (by positivity)
  have g2 : K * D ≤ 2 * k * T := mul_le_mul hK2 h_step_hyp_27566 hD0 (by positivity)
  have h_eq_hyp_9582 : K * D * (σ' * ε) ≤ 2 * k * T * (σ' * ε) := mul_le_mul_of_nonneg_right g2 (by positivity)
  have f2 : K * D * (σ' * ε) * ε ≤ K * D * (σ' * ε) :=
    mul_le_of_le_one_right (by positivity) prop_fld_734
  have linear_recurrence_eq_lem_228 : K * ε ≤ 2 * k * σ' * ε := by
    have := mul_le_mul hK2 hσ (by norm_num) (by positivity)
    nlinarith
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
  have complex_analytic_eq_lem_314 : k * σ' * ε * (9 * T + 62) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have h_step_hyp_35508 : h_step_hyp_52440 * ε ≤ (K * (1 + D * σ' * ε) + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right h_ne_zero_hyp_980 hε0
  have h_eq_hyp_8740 : K * D * (σ' * ε) * ε ≤ 2 * k * T * (σ' * ε) := f2.trans h_eq_hyp_9582
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_13836
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  linarith [linear_recurrence_eq_lem_96, f1, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278, core_arithmetic_eq_lem_20046, complex_analytic_eq_lem_314, h_step_hyp_35508, h_eq_hyp_8740]

theorem convex_measure_le_lem_3930 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ} {o : ℝ}
    (hy : PolynomialRingsNs52.WittSubspaceNs982 y ((R : ℝ) / t) o) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    dist (t • y.Y X) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • y.Y X)) ≤ 2 * (t * o) + 1 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have matrix_linear_exists_lem_1318 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have matrix_linear_mem_lem_1702 : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : ConvexMeasureExactNs (t • u) (R : ℝ) := by
    have := ConvexMeasureNs1612.convex_measure_prop_lem_1736 hu matrix_linear_exists_lem_1318
    rwa [mul_div_cancel₀ _ matrix_linear_mem_lem_1702.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ t * o := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hd matrix_linear_mem_lem_1702.le
  have h1 := ConvexMeasureNs1612.convex_measure_le_lem_1512 (x := t • y.Y X) hu'
  have h2 := ConvexMeasureNs1612.convex_measure_le_lem_3468 R (t • y.Y X)
  linarith

theorem convex_measure_le_of_log_lem_14 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ₁ Γ₂ : Type} {X₁ : towerBound → Γ₁} {X₂ : towerBound → Γ₂} (h1 : Loc X₁) (h2 : Loc X₂)
    {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₁) ≤ T)
    (hn2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₂) ≤ T) (t : ℝ≥0) {R : ℕ}
    (hR : (t : ℝ) * (2 * (20 * T * (1 + Real.log (T / δ)))) ≤ R) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₁ ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₂))
      (t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₁ ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₂) ≤ 4 * t * δ + 1 := by
  have h_le_hyp_1782 : H X₁ ≤ T ^ 2 := by
    rw [← convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) h1]
    exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hn1 2
  have h_step_hyp_49376 : H X₂ ≤ T ^ 2 := by
    rw [← convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) h2]
    exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hn2 2
  obtain ⟨y₁, hy₁, hd₁, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 h1 hT hδ hδ1 h_le_hyp_1782
  obtain ⟨y₂, hy₂, hd₂, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 h2 hT hδ hδ1 h_step_hyp_49376
  set x := t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₁ ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₂ with hx
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have hu : ConvexMeasureExactNs (t • y₁ ⊞₂ t • y₂) ((R : ℕ) : ℝ) :=
    ((hy₁.range.smul t).box (hy₂.range.smul t)).mono (by linarith)
  have hd : dist x (t • y₁ ⊞₂ t • y₂) ≤ 2 * t * δ := by
    have e := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₁) (t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₂) (t • y₁) (t • y₂)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₁), dist_comm (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₂)] at e
    have e1 := mul_le_mul_of_nonneg_left hd₁ matrix_linear_exists_lem_1318
    have e2 := mul_le_mul_of_nonneg_left hd₂ matrix_linear_exists_lem_1318
    linarith
  have h3 := ConvexMeasureNs1612.convex_measure_le_lem_1512 (x := x) hu
  have h4 := ConvexMeasureNs1612.convex_measure_le_lem_3468 R x
  rw [dist_comm]
  linarith

theorem log_card_le_lem_104 {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)] {T : ℝ}
    (hT : 0 ≤ T) (hM : (Fintype.card σ : ℝ) ≤ T) (hN : ∀ α, Real.log (N α) ≤ T / 100) :
    Real.log (Fintype.card (Box N)) ≤ T ^ 2 := by
  have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
    simp only [CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card]
    push_cast
    rfl
  rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (T / 100) := by
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hN α
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs196
