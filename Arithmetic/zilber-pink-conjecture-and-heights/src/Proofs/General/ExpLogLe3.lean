import Proofs.Topology.ZmodPrimeFilter7

noncomputable section
namespace aux_sym_5167.E.AuxNs1686

theorem exp_le_lem_175 (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2

theorem exp_le_lem_81 (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have aux_sym_9449 : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp aux_sym_9449
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have aux_sym_6142 : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ aux_sym_6142]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (exp_le_lem_175 _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]

theorem log_le_lem_682 : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem aux_lem_29100 : logDef_62 := by
  intro M n J aux_sym_5952
  have h_step_49090 : (3 : ℝ) ^ aux_sym_7208 M n ≤ J := by
    have h := aux_sym_5952
    unfold AuxNs5377 at h
    push_cast at h
    exact h
  have h_step_15765 : 0 < J := lt_of_lt_of_le (by positivity) h_step_49090
  have h_step_17757 := log_le_lem_682
  have h_step_40938 : (aux_sym_7208 M n : ℝ) = (aux_sym_5477 M n : ℝ) ^ 2 + 10 ^ 6 * ((aux_sym_5687 M n : ℝ) + 1) ^ 3 + (aux_sym_4221 M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [aux_sym_7208]; push_cast; ring
  have h_step_41314 : (aux_sym_7208 M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ aux_sym_7208 M n) ≤ Real.log J := Real.log_le_log (by positivity) h_step_49090
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ aux_sym_7208 M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log h_step_15765).symm
  have hK2 : (0 : ℝ) ≤ (aux_sym_5477 M n : ℝ) ^ 2 := by positivity
  have aux_sym_1236 : (0 : ℝ) ≤ 10 ^ 6 * ((aux_sym_5687 M n : ℝ) + 1) ^ 3 := by positivity
  have aux_sym_9176 : (0 : ℝ) ≤ (aux_sym_4221 M n : ℝ) := Nat.cast_nonneg _
  have aux_sym_1930 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have aux_sym_4786 : aux_sym_8380 ≤ Real.log J := by unfold aux_sym_8380; linarith
  have h_step_19614 : (10 : ℝ) ^ 30 ≤ Real.log J := aux_sym_4786
  have aux_sym_799 : (1 : ℝ) ≤ Real.log J := by linarith
  have h_step_34463 : Real.log J ^ aux_sym_5477 M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact exp_le_lem_81 _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ aux_sym_5477 M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ aux_sym_799 ha) h_step_34463
  have hbc : aux_sym_2422 M n * aux_sym_3954 n ≤ aux_sym_5477 M n := by unfold aux_sym_5477; omega
  have hCK : aux_sym_4221 M n ≤ aux_sym_5477 M n := by unfold aux_sym_5477; omega
  have h_step_44602 : 10 * (aux_sym_2422 M n + 30) ≤ aux_sym_5477 M n := by unfold aux_sym_5477; omega
  refine ⟨aux_sym_4786, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have h_step_51051 : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ aux_sym_2422 M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ aux_sym_5687 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold aux_sym_2422; omega
  have h_step_24035 : (M : ℝ) ≤ (aux_sym_5687 M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (aux_sym_5687 M n : ℝ) := Nat.cast_nonneg _
  have h_step_54988 : (aux_sym_5687 M n : ℝ) ≤ 10 ^ 6 * ((aux_sym_5687 M n : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hx0 3, sq_nonneg (aux_sym_5687 M n : ℝ)]
  have h_step_36891 : Real.log J ≤ Real.log J ^ 2 := by nlinarith
  exact ⟨le_rfl, h_step_51051, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ h_step_44602⟩

end aux_sym_5167.E.AuxNs1686
