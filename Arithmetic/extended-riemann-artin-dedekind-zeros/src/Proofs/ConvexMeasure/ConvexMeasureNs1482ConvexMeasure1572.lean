module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace ConvexMeasureNs1524

theorem convex_measure_prop_lem_1572 {Γ Δ : Type} {Y : towerBound → Γ} {Z : towerBound → Δ} (h : IsConvexMeasureEqPred184 Y Z) {y : w.A.M.F} (hy : ConvexMeasureConeNs2 Y y) :
    ConvexMeasureConeNs2 Z y := by
  intro r hr
  apply hy r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem zmod_eventually_lem_12 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : w.A.M.F) := fun r _ => convex_measure_eq_zero_lem_972 r

theorem convex_measure_le_lem_1508 (u v : w.A.M.F) : norm_integral_eq_of_measurable_lem (u ⊞₂ v) ≤ norm_integral_eq_of_measurable_lem u + norm_integral_eq_of_measurable_lem v := by
  have h := convex_measure_eq_lem_7224 u v 0 0
  rw [convex_measure_eq_lem_2852] at h
  exact h

theorem small (T e : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) :
    100 * e * T ≤ 1 ∧ 100 * e * T + 3 * √T / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  set u := T ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos val_fld_2864 _
  have h_ne_zero_hyp_1914 : u ^ 6 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_eq_hyp_1932 : 1000 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 6 < 1000 ^ 6 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h_step_hyp_41014 : (1000 : ℝ) ^ 6 ≤ 10 ^ 5000 :=
      calc (1000 : ℝ) ^ 6 = 10 ^ 18 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have core_arithmetic_eq_lem_23628 : (10 : ℝ) ^ 5000 ≤ u ^ 6 := h_ne_zero_hyp_1914 ▸ hT
    exact absurd (h1.trans_le (h_step_hyp_41014.trans core_arithmetic_eq_lem_23628)) (lt_irrefl _)
  have hsq : √T = u ^ 3 := by
    rw [← h_ne_zero_hyp_1914, show u ^ 6 = (u ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h_sum_hyp_8 : T ^ (-((1 / 3 : ℝ) ^ 1)) = (u ^ 2)⁻¹ := by
    rw [show ((1 / 3 : ℝ)) ^ 1 = 1 / 3 by norm_num, Real.rpow_neg val_fld_2864.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have matrix_linear_eq_zero_lem_1192 : T ^ (-20 : ℝ) = (u ^ 120)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  rw [matrix_linear_eq_zero_lem_1192] at he
  rw [h_sum_hyp_8, hsq, ← h_ne_zero_hyp_1914]
  have hu1 : (1 : ℝ) ≤ u := le_trans (by norm_num) h_eq_hyp_1932
  have h_step_hyp_48100 : u ^ 10 ≤ u ^ 120 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_eq_hyp_32 : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 120 := by
    have : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 6 * (u * u ^ 3) := by gcongr
    nlinarith [show u ^ 6 * (u * u ^ 3) = u ^ 10 by ring]
  have hA : e * u ^ 6 ≤ (1000 * u ^ 3)⁻¹ := by
    calc e * u ^ 6 ≤ (u ^ 120)⁻¹ * u ^ 6 := by gcongr
      _ ≤ (1000 * u ^ 3)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
  have hB : 3 * u ^ 3 / u ^ 6 = 3 * (u ^ 3)⁻¹ := by
    field_simp
  have hC : (u ^ 3)⁻¹ ≤ (u ^ 2)⁻¹ / 1000 := by
    rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hu0 2]
  have hD : (1000 * u ^ 3)⁻¹ = (u ^ 3)⁻¹ / 1000 := by
    field_simp
  rw [hD] at hA
  have h2 : 0 ≤ (u ^ 2)⁻¹ := by positivity
  constructor
  · have : (u ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    nlinarith
  · rw [hB]
    nlinarith

theorem convex_measure_le_lem_1734 {T : ℝ} (h_le_hyp_13692 : (100 : ℝ) ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T / 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_le_hyp_13692
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs := Real.sq_sqrt val_fld_2864.le
  have hs0 := Real.sqrt_nonneg T
  have h2 : 2 ≤ √T := by
    by_contra norm_le_lem_26
    push_neg at norm_le_lem_26
    have h4 := mul_lt_mul'' norm_le_lem_26 norm_le_lem_26 hs0 hs0
    have h5 : √T ^ 2 < 4 := by rw [sq]; linarith
    rw [hs] at h5
    linarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2)]

theorem sum_eq_lem_1202 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k} (hX : CombinatoricsGraphNs454 h_eq_hyp_9606)
    {x x' : κ → w.A.M.F} (hx : ∀ k, x k ∈ absDef_476 w.A (h_eq_hyp_9606 k)) (hx' : ∀ k, x' k ∈ absDef_476 w.A (h_eq_hyp_9606 k)) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') = ∑ k, tensorLiouvilleDef_126 (x k) (x' k) := by
  obtain ⟨-, -, hip, -⟩ := sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) (Z' := fun _ : towerBound => ()) hX
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 hX.1)) (fun k => core_arithmetic_mem_lem_642 w.A (h_eq_hyp_9606 k))
    (fun k y hy => ⟨convex_measure_eq_lem_3976 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (zmod_eventually_lem_12 (w := w) _) (zmod_eventually_lem_12 (w := w) _)
  simpa using hip

theorem abs_le_lem_438 (N : ℕ) : √(N : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    have hs := Real.sq_sqrt (le_trans zero_le_one h1)
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith

end ConvexMeasureNs1524

end ArtinDedekindLSeries.ConvexMeasureNs1482

