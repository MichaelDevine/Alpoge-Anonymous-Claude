module

public import Proofs.Integration.IntegralComplexExp

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem exp_log_le_of_finset_lem {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 : ℝ} (hη : 0 < η) (h_step_18742 : η ≤ β)
    (hβ : β ≤ 1 / 16) (hε : 0 < ε) (h_step_12429 : ε < 1 / 8) (hc1 : 0 < c1) (hΔ : 0 < Δ)
    (hu0 : 1 ≤ 2 * ε * T) (h_step_36546 : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_step_17733 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_step_32964 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ ≤ T) (τ : G) :
    Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε ≤
        expDef_58 ε T Δ r ∧
      (expDef_58 ε T Δ r : ℝ) ≤
        Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε + 1 ∧
      Real.exp (ε * T) ≤ expDef_58 ε T Δ r ∧ (expDef_58 ε T Δ r : ℝ) ≤ Real.exp (9 / 10 * T) ∧
      Real.log (expDef_58 ε T Δ r) ≤ (2 * ε * T + r * Δ) / 2 + Real.log (2 / ε) ∧
      0 < finsetSumDef_143 η β (auxDef_11451 φ ε T Δ τ r) ∧
      c1 * expDef_58 ε T Δ r ≤ η * finsetSumDef_143 η β (auxDef_11451 φ ε T Δ τ r) ∧
      η * finsetSumDef_143 η β (auxDef_11451 φ ε T Δ τ r) ≤ expDef_58 ε T Δ r := by
  have aux_sym_4786 : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  set u0 := 2 * ε * T with h_step_4638
  set b := u0 / (u0 + r * Δ) with h_step_48490
  set E := Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε with h_step_41183
  have h_step_35286 : 0 < u0 := by linarith
  have hb1 : b ≤ 1 := by rw [h_step_48490, div_le_one (by positivity)]; linarith
  have h_step_1141 : ε ≤ b := by
    rw [h_step_48490, le_div_iff₀ (by positivity)]
    have h1 : u0 + r * Δ ≤ u0 + T := by linarith
    have h2 : ε * (u0 + T) ≤ u0 := by rw [h_step_4638]; nlinarith
    nlinarith
  have aux_sym_989 : 0 < b := lt_of_lt_of_le hε h_step_1141
  have aux_sym_4735 : Real.exp (ε * T) ≤ E := by
    rw [h_step_41183, le_div_iff₀ hε]
    have h1 : 1 ≤ Real.exp ((r : ℝ) * Δ / 2) := Real.one_le_exp (by positivity)
    have h2 : 0 < Real.exp (ε * T) := Real.exp_pos _
    have h3 : ε ≤ b * Real.exp ((r : ℝ) * Δ / 2) := by nlinarith
    calc Real.exp (ε * T) * ε ≤ Real.exp (ε * T) * (b * Real.exp ((r : ℝ) * Δ / 2)) :=
          mul_le_mul_of_nonneg_left h3 h2.le
      _ = _ := by ring
  have hEpos : 0 ≤ E := by positivity
  have hn1 : E ≤ expDef_58 ε T Δ r := by
    unfold expDef_58
    exact Nat.le_ceil _
  have hn2 : (expDef_58 ε T Δ r : ℝ) ≤ E + 1 := by
    unfold expDef_58
    exact (Nat.ceil_lt_add_one hEpos).le
  have h_step_18616 : E ≤ (1 / ε) * Real.exp ((ε + 1 / 2) * T) := by
    rw [h_step_41183]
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
  have aux_sym_10764 : (1 / ε) * Real.exp ((ε + 1 / 2) * T) + 1 ≤ Real.exp (9 / 10 * T) := by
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
  have hnpos : (0 : ℝ) < expDef_58 ε T Δ r := lt_of_lt_of_le (Real.exp_pos _) (aux_sym_4735.trans hn1)
  have aux_sym_5417 : Real.log (expDef_58 ε T Δ r) ≤ (2 * ε * T + r * Δ) / 2 + Real.log (2 / ε) := by
    have h_step_8508 : 1 ≤ E := le_trans (Real.one_le_exp (by positivity)) aux_sym_4735
    have h1 : Real.log (expDef_58 ε T Δ r) ≤ Real.log (2 * E) :=
      Real.log_le_log hnpos (by linarith)
    have h2 : Real.log (2 * E) = Real.log 2 + ε * T + Real.log b + (r : ℝ) * Δ / 2 - Real.log ε := by
      rw [h_step_41183, Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hε.ne',
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) aux_sym_989.ne',
        Real.log_exp, Real.log_exp]
      ring
    have h3 : Real.log b ≤ 0 := Real.log_nonpos aux_sym_989.le hb1
    have h4 : Real.log (2 / ε) = Real.log 2 - Real.log ε := Real.log_div (by norm_num) hε.ne'
    rw [h2] at h1
    linarith
  have hml := h_step_32964 τ ⌊(r : ℝ) * Δ⌋₊ (expDef_58 ε T Δ r) (aux_sym_4735.trans hn1) (by linarith)
  have h_step_21305 : c1 * expDef_58 ε T Δ r ≤ η * finsetSumDef_143 η β (auxDef_11451 φ ε T Δ τ r) := by
    unfold finsetSumDef_143 auxDef_11451
    exact hml
  have h_step_23440 : 0 < finsetSumDef_143 η β (auxDef_11451 φ ε T Δ τ r) := by
    have : 0 < c1 * (expDef_58 ε T Δ r : ℝ) := mul_pos hc1 hnpos
    have h2 : 0 < η * finsetSumDef_143 η β (auxDef_11451 φ ε T Δ τ r) := lt_of_lt_of_le this h_step_21305
    exact pos_of_mul_pos_right h2 hη.le
  have h_step_5347 : η * finsetSumDef_143 η β (auxDef_11451 φ ε T Δ τ r) ≤ expDef_58 ε T Δ r := by
    unfold finsetSumDef_143 auxDef_11451
    have h1 : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ ⌊(r : ℝ) * Δ⌋₊ (expDef_58 ε T Δ r) k ≤
        (⌊β / η⌋₊ + 1) * (expDef_58 ε T Δ r : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), (expDef_58 ε T Δ r : ℝ) :=
            Finset.sum_le_sum fun k _ => (h_step_17733 _ _ _ _).2
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h2 : η * (⌊β / η⌋₊ : ℝ) ≤ β := by
      have := Nat.floor_le (div_nonneg (hη.le.trans h_step_18742) hη.le)
      rw [le_div_iff₀ hη] at this
      linarith
    have h3 : η * ((⌊β / η⌋₊ : ℝ) + 1) ≤ 1 := by nlinarith
    calc η * _ ≤ η * ((⌊β / η⌋₊ + 1) * (expDef_58 ε T Δ r : ℝ)) := mul_le_mul_of_nonneg_left h1 hη.le
      _ = (η * ((⌊β / η⌋₊ : ℝ) + 1)) * (expDef_58 ε T Δ r : ℝ) := by ring
      _ ≤ 1 * (expDef_58 ε T Δ r : ℝ) := mul_le_mul_of_nonneg_right h3 hnpos.le
      _ = _ := one_mul _
  exact ⟨hn1, hn2, aux_sym_4735.trans hn1, hn2.trans (by linarith), aux_sym_5417, h_step_23440,
    h_step_21305, h_step_5347⟩

end aux_sym_10207.AuxNs1330
