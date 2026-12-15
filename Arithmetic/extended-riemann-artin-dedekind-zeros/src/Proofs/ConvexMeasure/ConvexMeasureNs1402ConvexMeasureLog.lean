module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18
public import Proofs.CoreArithmetic.CoreArithmeticNs2382LogLe454
public import Proofs.ConvexMeasure.ConvexMeasureNs1914ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1200LogExists18
public import Proofs.ConvexMeasure.ConvexMeasureNs1688ConvexMeasureExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1402

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem convex_measure_prop_of_log_card_lem_38 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α)) (diff_on_diff_exists_lem_8 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ α, ZMod (Q' α)) (A : towerBound → ∀ α, ZMod (Q α)) (h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A)) :
    w.ConvexMeasureNs14 (zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A)) (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T) := by
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_5458
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_7092
  have ha0 : 0 < a := Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_25766 : a ^ 1000 = sc.T := by
    rw [h_step_hyp_7092, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [h_step_hyp_7092, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_le_hyp_13106 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [h_step_hyp_25766, ← pow_mul] at h
    exact absurd val_fld_5458 (not_le.2 h)
  clear val_fld_5458
  have polynomial_rings_lt_lem_106 : 1 ≤ a := le_trans (by norm_num) h_le_hyp_13106
  have h_step_hyp_47444 : a ^ 1000 ≤ sc.G := by rw [h_step_hyp_25766]; exact sc.polynomial_rings_le_lem_1844
  have val_fld_2938 : 1 ≤ sc.G := le_trans (one_le_pow₀ polynomial_rings_lt_lem_106) h_step_hyp_47444
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_10960 : (r : ℝ) + ρ₀ ≤ a := hρ
  obtain ⟨-, h_exists_hyp_264⟩ := ConvexMeasureNs1914.log_le_lem_788 (K := (r : ℝ) + ρ₀) h_le_hyp_13106 h_step_hyp_47444 (by positivity) hr0 (by linarith) h_le_hyp_10960
  have h_le_hyp_3060 := CoreArithmeticNs2382.log_le_lem_454 h_le_hyp_13106 h_step_hyp_47444 hr0 h_lt_hyp_894 h_le_hyp_10960
  rw [hb]
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have h_le_hyp_14544 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left val_fld_2938 (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have h_step_hyp_48100 : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13106 10
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans h_step_hyp_48100 h_le_hyp_14544)
  have val_fld_6544 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  have hS0 : 0 < S₁ := by linarith
  obtain ⟨ω, hω⟩ := ConvexMeasureNs1914.convex_measure_le_lem_3788 ((S₁ ^ 9) ^ 140)
  have h_card_lt_hyp : ConvexMeasureStruct30 (S₁ ^ 9) S₁ S₁⁻¹ :=
    { prop_fld_1016 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ val_fld_6544 (by norm_num)))
      prop_fld_2148 := hS1
      prop_fld_396 := le_self_pow₀ val_fld_6544 (by norm_num)
      prop_fld_560 := pow_le_pow_right₀ val_fld_6544 (by norm_num)
      prop_fld_1112 := by rw [one_div]
      prop_fld_2226 := inv_le_one_of_one_le₀ val_fld_6544
      coeff_nat_deg_sum_iff_lem := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum fun α _ => diff_on_diff_exists_lem_8 α
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have h_le_hyp_12472 : WittSubspaceNs42 (IsZmodPropPred ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := by
    have h := ConvexMeasureNs1200.convex_measure_prop_of_card_lem_30 mvpoly_poly_supp_mem_lem_114 ρ₀ hρ J hnm
    rw [hb] at h
    exact h
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num)) h_le_hyp_14544
  have h_mem_hyp_2646 : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ val_fld_6544)
  have hD : a ^ 10 * sc.G ^ 2 + (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ ^ 9 / 10 ^ 9 := by
    have h1 : (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) := by
      have : 0 ≤ S₁ ^ 6 * Real.log (S₁ ^ 9) := mul_nonneg (by positivity) h_mem_hyp_2646
      nlinarith
    linarith
  have log_height_finrank_le_lem_62 := ConvexMeasureNs1688.convex_measure_prop_of_log_prod_lem_8 (q' := Q') h_card_lt_hyp v ρ₀ (by linarith) polynomial_rings_lt_lem_106 haS hH h_le_hyp_3060 hD h_le_hyp_12472
  have happ := log_height_finrank_le_lem_62 (mvpoly_poly_eq_lem_28 X A) h_step_hyp_31534
  refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ happ h_le_hyp_3060 hD ?_
  have h_step_hyp_40776 : 2 * ((r : ℝ) + ρ₀) + r + 1 ≤ 4 * a := by linarith
  have h4 : 4 * a * sc.T ≤ S₁ := by
    rw [← h_step_hyp_25766, hS₁]
    have h_eq_hyp_32 : (2 : ℝ) ≤ a ^ 9 := le_trans (by linarith) (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num))
    have e : 2 * a ^ 10 * a ^ 1000 = (2 * a ^ 9) * (a * a ^ 1000) := by ring
    have hA : 0 ≤ a * a ^ 1000 := by positivity
    have h5 : 4 * a * a ^ 1000 ≤ 2 * a ^ 10 * a ^ 1000 := by
      rw [e]
      nlinarith
    have core_arithmetic_eq_lem_23628 : 2 * a ^ 10 * a ^ 1000 ≤ 2 * a ^ 10 * sc.G := mul_le_mul_of_nonneg_left h_step_hyp_47444 (by positivity)
    linarith
  have h7 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 1 / sc.T := by
    have h_dvd_hyp_98 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 4 * a * S₁⁻¹ :=
      mul_le_mul_of_nonneg_right h_step_hyp_40776 (inv_nonneg.2 hS0.le)
    have h_eq_hyp_32 : 4 * a * S₁⁻¹ ≤ 1 / sc.T := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hS0 val_fld_2864]
      linarith
    linarith
  have e2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
  rw [e2]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1402
