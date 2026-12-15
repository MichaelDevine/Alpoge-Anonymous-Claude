module

public import Proofs.CoreArithmetic.ConvexMeasureNs374Exp54

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem convex_measure_prop_of_log_exp_lem_2 {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 : ℝ} (hη : 0 < η) (h_le_hyp_5230 : η ≤ β)
    (hβ : β ≤ 1 / 16) (hε : 0 < ε) (h_step_hyp_14102 : ε < 1 / 8) (hc1 : 0 < c1) (hΔ : 0 < Δ)
    (hu0 : 1 ≤ 2 * ε * T) (h_log_hyp_348 : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_step_hyp_20040 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_measurable_hyp_72 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ ≤ T) (τ : G) :
    Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε ≤
        expDef_54 ε T Δ r ∧
      (expDef_54 ε T Δ r : ℝ) ≤
        Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε + 1 ∧
      Real.exp (ε * T) ≤ expDef_54 ε T Δ r ∧ (expDef_54 ε T Δ r : ℝ) ≤ Real.exp (9 / 10 * T) ∧
      Real.log (expDef_54 ε T Δ r) ≤ (2 * ε * T + r * Δ) / 2 + Real.log (2 / ε) ∧
      0 < sumDef_600 η β (coreArithmeticDef_2360 φ ε T Δ τ r) ∧
      c1 * expDef_54 ε T Δ r ≤ η * sumDef_600 η β (coreArithmeticDef_2360 φ ε T Δ τ r) ∧
      η * sumDef_600 η β (coreArithmeticDef_2360 φ ε T Δ τ r) ≤ expDef_54 ε T Δ r := by
  have val_fld_2864 : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  set u0 := 2 * ε * T with h_step_hyp_5278
  set b := u0 / (u0 + r * Δ) with h_step_hyp_54758
  set E := Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε with h_step_hyp_46612
  have h_lt_hyp_1450 : 0 < u0 := by linarith
  have hb1 : b ≤ 1 := by rw [h_step_hyp_54758, div_le_one (by positivity)]; linarith
  have h_le_hyp_318 : ε ≤ b := by
    rw [h_step_hyp_54758, le_div_iff₀ (by positivity)]
    have h1 : u0 + r * Δ ≤ u0 + T := by linarith
    have h2 : ε * (u0 + T) ≤ u0 := by rw [h_step_hyp_5278]; nlinarith
    nlinarith
  have polynomial_rings_eq_lem_496 : 0 < b := lt_of_lt_of_le hε h_le_hyp_318
  have val_fld_2826 : Real.exp (ε * T) ≤ E := by
    rw [h_step_hyp_46612, le_div_iff₀ hε]
    have h1 : 1 ≤ Real.exp ((r : ℝ) * Δ / 2) := Real.one_le_exp (by positivity)
    have h2 : 0 < Real.exp (ε * T) := Real.exp_pos _
    have h3 : ε ≤ b * Real.exp ((r : ℝ) * Δ / 2) := by nlinarith
    calc Real.exp (ε * T) * ε ≤ Real.exp (ε * T) * (b * Real.exp ((r : ℝ) * Δ / 2)) :=
          mul_le_mul_of_nonneg_left h3 h2.le
      _ = _ := by ring
  have hEpos : 0 ≤ E := by positivity
  have hn1 : E ≤ expDef_54 ε T Δ r := by
    unfold expDef_54
    exact Nat.le_ceil _
  have hn2 : (expDef_54 ε T Δ r : ℝ) ≤ E + 1 := by
    unfold expDef_54
    exact (Nat.ceil_lt_add_one hEpos).le
  have h_le_hyp_5188 : E ≤ (1 / ε) * Real.exp ((ε + 1 / 2) * T) := by
    rw [h_step_hyp_46612]
    have h1 : Real.exp ((r : ℝ) * Δ / 2) ≤ Real.exp (T / 2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (ε * T) * Real.exp (T / 2) = Real.exp ((ε + 1 / 2) * T) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) ≤ Real.exp ((ε + 1 / 2) * T) := by
      rw [← h2]
      have := Real.exp_pos (ε * T)
      have := Real.exp_pos ((r : ℝ) * Δ / 2)
      calc Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2)
          ≤ Real.exp (ε * T) * 1 * Real.exp (T / 2) := by gcongr
        _ = _ := by ring
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have mvpoly_poly_ideal_exists_lem_42 : (1 / ε) * Real.exp ((ε + 1 / 2) * T) + 1 ≤ Real.exp (9 / 10 * T) := by
    have h1 : 1 ≤ Real.exp ((ε + 1 / 2) * T) := Real.one_le_exp (by positivity)
    have h2 : (1 / ε) * Real.exp ((ε + 1 / 2) * T) + 1 ≤ (1 / ε + 1) * Real.exp ((ε + 1 / 2) * T) := by
      nlinarith
    have h3 : 1 / ε + 1 ≤ Real.exp (11 / 40 * T) := by
      have h4 : Real.log (1 / ε + 1) ≤ 11 / 40 * T := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 / ε + 1 by
        have : 0 < 1 / ε := by positivity
        linarith)]
      calc 1 / ε + 1 = Real.exp (Real.log (1 / ε + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 h4
    have h5 : Real.exp (11 / 40 * T) * Real.exp ((ε + 1 / 2) * T) ≤ Real.exp (9 / 10 * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ (1 / ε + 1) * Real.exp ((ε + 1 / 2) * T) := h2
      _ ≤ Real.exp (11 / 40 * T) * Real.exp ((ε + 1 / 2) * T) := by gcongr
      _ ≤ _ := h5
  have hnpos : (0 : ℝ) < expDef_54 ε T Δ r := lt_of_lt_of_le (Real.exp_pos _) (val_fld_2826.trans hn1)
  have diff_on_diff_exists_lem_8 : Real.log (expDef_54 ε T Δ r) ≤ (2 * ε * T + r * Δ) / 2 + Real.log (2 / ε) := by
    have h_step_hyp_9682 : 1 ≤ E := le_trans (Real.one_le_exp (by positivity)) val_fld_2826
    have h1 : Real.log (expDef_54 ε T Δ r) ≤ Real.log (2 * E) :=
      Real.log_le_log hnpos (by linarith)
    have h2 : Real.log (2 * E) = Real.log 2 + ε * T + Real.log b + (r : ℝ) * Δ / 2 - Real.log ε := by
      rw [h_step_hyp_46612, Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hε.ne',
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) polynomial_rings_eq_lem_496.ne',
        Real.log_exp, Real.log_exp]
      ring
    have h3 : Real.log b ≤ 0 := Real.log_nonpos polynomial_rings_eq_lem_496.le hb1
    have h4 : Real.log (2 / ε) = Real.log 2 - Real.log ε := Real.log_div (by norm_num) hε.ne'
    rw [h2] at h1
    linarith
  have hml := h_measurable_hyp_72 τ ⌊(r : ℝ) * Δ⌋₊ (expDef_54 ε T Δ r) (val_fld_2826.trans hn1) (by linarith)
  have h_step_hyp_24042 : c1 * expDef_54 ε T Δ r ≤ η * sumDef_600 η β (coreArithmeticDef_2360 φ ε T Δ τ r) := by
    unfold sumDef_600 coreArithmeticDef_2360
    exact hml
  have h_lt_hyp_926 : 0 < sumDef_600 η β (coreArithmeticDef_2360 φ ε T Δ τ r) := by
    have : 0 < c1 * (expDef_54 ε T Δ r : ℝ) := mul_pos hc1 hnpos
    have h2 : 0 < η * sumDef_600 η β (coreArithmeticDef_2360 φ ε T Δ τ r) := lt_of_lt_of_le this h_step_hyp_24042
    exact pos_of_mul_pos_right h2 hη.le
  have h_step_hyp_6124 : η * sumDef_600 η β (coreArithmeticDef_2360 φ ε T Δ τ r) ≤ expDef_54 ε T Δ r := by
    unfold sumDef_600 coreArithmeticDef_2360
    have h1 : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ ⌊(r : ℝ) * Δ⌋₊ (expDef_54 ε T Δ r) k ≤
        (⌊β / η⌋₊ + 1) * (expDef_54 ε T Δ r : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), (expDef_54 ε T Δ r : ℝ) :=
            Finset.sum_le_sum fun k _ => (h_step_hyp_20040 _ _ _ _).2
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h2 : η * (⌊β / η⌋₊ : ℝ) ≤ β := by
      have := Nat.floor_le (div_nonneg (hη.le.trans h_le_hyp_5230) hη.le)
      rw [le_div_iff₀ hη] at this
      linarith
    have h3 : η * ((⌊β / η⌋₊ : ℝ) + 1) ≤ 1 := by nlinarith
    calc η * _ ≤ η * ((⌊β / η⌋₊ + 1) * (expDef_54 ε T Δ r : ℝ)) := mul_le_mul_of_nonneg_left h1 hη.le
      _ = (η * ((⌊β / η⌋₊ : ℝ) + 1)) * (expDef_54 ε T Δ r : ℝ) := by ring
      _ ≤ 1 * (expDef_54 ε T Δ r : ℝ) := mul_le_mul_of_nonneg_right h3 hnpos.le
      _ = _ := one_mul _
  exact ⟨hn1, hn2, val_fld_2826.trans hn1, hn2.trans (by linarith), diff_on_diff_exists_lem_8, h_lt_hyp_926,
    h_step_hyp_24042, h_step_hyp_6124⟩

end ArtinDedekindLSeries.ConvexMeasureNs374
