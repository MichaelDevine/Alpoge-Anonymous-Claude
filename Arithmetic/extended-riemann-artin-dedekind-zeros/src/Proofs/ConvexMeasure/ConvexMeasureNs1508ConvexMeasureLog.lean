module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs1808ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem convex_measure_prop_of_log_card_lem_50 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (c ρ₀ : ℝ≥0) (hc : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α)) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) (diff_on_diff_exists_lem_8 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul c (wittSubspaceDef_20 Q' v ρ₀ (IsZmodPropPred18 ρ₀ J))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := by
  have h_step_hyp_35390 := mvpoly_poly_supp_mem_lem_114
  obtain ⟨h_le_hyp_264, -, -⟩ := h_step_hyp_35390
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with h_step_hyp_17858
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_hyp_57466
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have core_arithmetic_exists_lem_758 : 0 ≤ k := Real.rpow_nonneg val_fld_2864.le _
  have h_mem_hyp_2734 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_le_hyp_13692 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_step_hyp_51584 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_le_hyp_264 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_le_hyp_264
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans (by norm_num) h_step_hyp_51584
  have h_step_hyp_47444 : sc.T ≤ G := sc.polynomial_rings_le_lem_1844
  have h_le_hyp_1632 : k ^ 20 ≤ sc.T := by rw [h_mem_hyp_2734]; exact pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_le_hyp_4478 : k ^ 20 ≤ G := h_le_hyp_1632.trans h_step_hyp_47444
  have h_le_hyp_13922 : k ^ 10 ≤ G := (pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)).trans h_le_hyp_4478
  have h_step_hyp_642 : k ≤ G := (le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)).trans h_le_hyp_4478
  have val_fld_2938 : 1 ≤ G := schemes_curves_mem_lem_272.trans h_step_hyp_642
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have h_le_hyp_7464 : (10 : ℝ) ^ 100 ≤ G := by
    have := pow_le_pow_left₀ (by norm_num) h_step_hyp_51584 20
    rw [← pow_mul] at this
    exact this.trans h_le_hyp_4478
  have val_fld_4718 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have hc0 : (0 : ℝ) ≤ c := c.2
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_eq_hyp_9468 : (c : ℝ) ≤ k := by linarith
  have hrk : (r : ℝ) + ρ₀ ≤ k := by linarith
  have hY := ArtinDedekindLSeries.ConvexMeasureNs1808.convex_measure_prop_of_card_lem_4 mvpoly_poly_supp_mem_lem_114 ρ₀ hrk J hnm
  rw [h_le_hyp_13692] at hY
  obtain ⟨ω, hω⟩ := ArtinDedekindLSeries.ConvexMeasureNs1808.convex_measure_le_lem_3788 ((G ^ 18) ^ 140)
  have h_eq_hyp_1778 : ConvexMeasureStruct30 (G ^ 18) (G ^ 2) (1 / G ^ 2) :=
    { prop_fld_1016 := by linarith [le_self_pow₀ val_fld_2938 (by norm_num : (18 : ℕ) ≠ 0)]
      prop_fld_2148 := by  linarith
      prop_fld_396 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
      prop_fld_560 := by  rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_2938 (by norm_num)
      prop_fld_1112 := le_rfl
      prop_fld_2226 := (div_le_one (by positivity)).2 (one_le_pow₀ val_fld_2938)
      coeff_nat_deg_sum_iff_lem := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ k ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), k := Finset.sum_le_sum fun α _ => diff_on_diff_exists_lem_8 α
      _ = N * k := by simp [Finset.sum_const, Finset.card_univ, h_step_hyp_57466]
      _ ≤ k * k := mul_le_mul_of_nonneg_right hnm core_arithmetic_exists_lem_758
      _ = k ^ 2 := by ring
  have h_log_le_hyp_990 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506]
  have hL : Real.log (k / (1 / G ^ 2)) ≤ 3 * G := by
    have h1 : k / (1 / G ^ 2) ≤ G ^ 3 := by
      rw [div_div_eq_mul_div, div_one, show G ^ 3 = G ^ 2 * G by ring, mul_comm]
      exact mul_le_mul_of_nonneg_left h_step_hyp_642 (by positivity)
    calc Real.log (k / (1 / G ^ 2)) ≤ Real.log (G ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * G := by linarith
  have h_log_hyp_268 : Real.log (G ^ 18) ≤ 18 * G := by
    rw [Real.log_pow]; push_cast; linarith
  have h_log_le_hyp_890 : 0 ≤ Real.log (G ^ 18) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
  have hA : 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 160 * k ^ 2 * G := by
    have h1 : (r : ℝ) + ρ₀ + 1 ≤ 2 * k := by linarith
    have h2 : 1 + Real.log (k / (1 / G ^ 2)) ≤ 4 * G := by linarith
    calc 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 20 * (2 * k) * k * (4 * G) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) core_arithmetic_exists_lem_758) h2
          · linarith [Real.log_nonneg (show (1 : ℝ) ≤ k / (1 / G ^ 2) by
              rw [div_div_eq_mul_div, div_one]; exact one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 (one_le_pow₀ val_fld_2938))]
          · positivity
      _ = 160 * k ^ 2 * G := by ring
  have core_arithmetic_eq_lem_1694 : k ^ 2 * G ≤ k ^ 10 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)) h_ne_zero_hyp_1506.le
  have h_le_hyp_916 : k ≤ k ^ 10 * G := by
    have := mul_le_mul (le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num : (10 : ℕ) ≠ 0)) val_fld_2938 zero_le_one (by positivity)
    linarith
  have hR1 : k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2 ≤
      200 * k ^ 10 * G := by
    nlinarith
  have h_le_hyp_5018 : 200 * k ^ 10 * G ≤ G ^ 2 := by
    have h1 : 200 * k ^ 10 ≤ k ^ 11 := by
      rw [show k ^ 11 = k * k ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg core_arithmetic_exists_lem_758 10)
    have h2 : k ^ 11 ≤ G := (pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)).trans h_le_hyp_4478
    calc 200 * k ^ 10 * G ≤ G * G := mul_le_mul_of_nonneg_right (h1.trans h2) h_ne_zero_hyp_1506.le
      _ = G ^ 2 := by ring
  have h_le_hyp_12954 : 3 * k ≤ G := by
    have : 3 * k ≤ k * k := mul_le_mul_of_nonneg_right (by linarith) core_arithmetic_exists_lem_758
    have h2 : k * k ≤ G := by rw [← pow_two]; exact (pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)).trans h_le_hyp_4478
    linarith
  have h_le_hyp_1936 : (r : ℝ) + 2 ≤ G := by linarith
  have val_fld_5152 : ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ 18 * G ^ 14 := by
    calc ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G * (G ^ 2) ^ 6 * (18 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_le_hyp_1936 (by positivity)) h_log_hyp_268 h_log_le_hyp_890 (by positivity)
      _ = 18 * G ^ 14 := by ring
  have hD0 : k ^ 10 * G ^ 2 ≤ G ^ 14 := by
    calc k ^ 10 * G ^ 2 ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_13922 (by positivity)
      _ = G ^ 3 := by ring
      _ ≤ G ^ 14 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have val_fld_2790 : (19 : ℝ) * 10 ^ 9 ≤ G ^ 4 := by
    have := le_self_pow₀ val_fld_2938 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hD : k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 18 / 10 ^ 9 := by
    have h1 : 19 * G ^ 14 * 10 ^ 9 ≤ G ^ 18 := by
      calc 19 * G ^ 14 * 10 ^ 9 = (19 * 10 ^ 9) * G ^ 14 := by ring
        _ ≤ G ^ 4 * G ^ 14 := mul_le_mul_of_nonneg_right val_fld_2790 (by positivity)
        _ = G ^ 18 := by ring
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hE := log_card_le_lem_26 (q' := Q') h_eq_hyp_1778 v ρ₀ (hrk.trans (h_step_hyp_642.trans val_fld_4718)) (σ := k) schemes_curves_mem_lem_272 (h_step_hyp_642.trans val_fld_4718) hH
    (hR1.trans h_le_hyp_5018) hD hY
  have polyCoeffSumDef_2 : (c : ℝ) ≤ G ^ 2 := h_eq_hyp_9468.trans (h_step_hyp_642.trans val_fld_4718)
  have hM := convex_measure_prop_of_zmod_lem_308 h_eq_hyp_1778 c polyCoeffSumDef_2 (hR1.trans h_le_hyp_5018) hD hE
  refine witt_subspace_prop_lem_1006 hM ?_ ?_ ?_
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2) ≤
        k * (200 * k ^ 10 * G) :=
      (mul_le_mul_of_nonneg_left hR1 hc0).trans (mul_le_mul_of_nonneg_right h_eq_hyp_9468 (by positivity))
    have h2 : k * (200 * k ^ 10 * G) ≤ G ^ 2 := by
      have h3 : k * (200 * k ^ 10) ≤ G := by
        have : 200 * k ^ 11 ≤ k ^ 12 := by
          rw [show k ^ 12 = k * k ^ 11 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h12 : k ^ 12 ≤ G := (pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)).trans h_le_hyp_4478
        calc k * (200 * k ^ 10) = 200 * k ^ 11 := by ring
          _ ≤ k ^ 12 := this
          _ ≤ G := h12
      calc k * (200 * k ^ 10 * G) = k * (200 * k ^ 10) * G := by ring
        _ ≤ G * G := mul_le_mul_of_nonneg_right h3 h_ne_zero_hyp_1506.le
        _ = G ^ 2 := by ring
    have h4 : 1 / G ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ val_fld_2938)
    have h5 : 2 * G ^ 2 ≤ G ^ 4 := by
      have : 2 ≤ G ^ 2 := by linarith
      calc 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 4 := by ring
    linarith
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18)) ≤
        G * (19 * G ^ 14) :=
      (mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (mul_le_mul_of_nonneg_right (h_eq_hyp_9468.trans h_step_hyp_642) (by positivity))
    have h2 : (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 12 * (18 * G) := by
      rw [← pow_mul]; exact mul_le_mul_of_nonneg_left h_log_hyp_268 (by positivity)
    have h3 : 37 * G ^ 15 ≤ G ^ 20 := by
      have h5 : (37 : ℝ) ≤ G ^ 5 := by linarith [le_self_pow₀ val_fld_2938 (by norm_num : (5 : ℕ) ≠ 0)]
      calc 37 * G ^ 15 ≤ G ^ 5 * G ^ 15 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = G ^ 20 := by ring
    have h4 : G ^ 13 ≤ G ^ 15 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have e1 : G * (19 * G ^ 14) = 19 * G ^ 15 := by ring
    have e2 : G ^ 12 * (18 * G) = 18 * G ^ 13 := by ring
    linarith
  ·
    set u : ℝ := 1 / sc.T ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have h_det_hyp_70 : 1 / G ^ 2 ≤ u := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2)
    have h2u : 2 / sc.T ^ 2 = 2 * u := by rw [hu]; ring
    have hw : 2 * ((r : ℝ) + ρ₀) + r + 3 ≤ 6 * k := by linarith
    have hw0 : 0 ≤ 2 * ((r : ℝ) + ρ₀) + r + 3 := by linarith
    have ho : 2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2) ≤ 8 * k * u := by
      have := mul_le_mul hw h_det_hyp_70 (by positivity) (by linarith)
      have h_le_hyp_2840 : 2 * u ≤ 2 * k * u := mul_le_mul_of_nonneg_right (by linarith) hu0
      rw [h2u]; linarith
    have h1 : (c : ℝ) * (2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2)) ≤ k * (8 * k * u) :=
      (mul_le_mul_of_nonneg_left ho hc0).trans (mul_le_mul_of_nonneg_right h_eq_hyp_9468 (by positivity))
    have h_eq_hyp_32 : 9 * k ^ 2 ≤ sc.T := by
      have : 9 * k ^ 2 ≤ k ^ 3 := by
        rw [show k ^ 3 = k * k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact this.trans (by rw [h_mem_hyp_2734]; exact pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num))
    have h_step_hyp_48100 : 9 * k ^ 2 * u ≤ 1 / sc.T := by
      calc 9 * k ^ 2 * u ≤ sc.T * u := mul_le_mul_of_nonneg_right h_eq_hyp_32 hu0
        _ = 1 / sc.T := by rw [hu]; field_simp
    have e1 : k * (8 * k * u) = 8 * k ^ 2 * u := by ring
    have h_step_hyp_13094 : u ≤ k ^ 2 * u := le_mul_of_one_le_left hu0 (one_le_pow₀ schemes_curves_mem_lem_272)
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508

