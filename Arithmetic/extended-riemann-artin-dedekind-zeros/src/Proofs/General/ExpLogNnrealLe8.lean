module
public import Proofs.Measure.MeasureExpLogDefs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_10207.AuxNs207

private theorem log_le_lem_60 {T S Θ h τ Y z U M q : ℝ} {n r' : ℕ}
    (hT : 100 ≤ T) (hS : 10 ≤ S) (hST : S ^ 2 ≤ T) (hr' : (r' : ℝ) ≤ S) (h_step_23845 : 0 ≤ Θ) (hΘ : Θ ≤ S)
    (h_step_32202 : Real.log h ≤ S) (hh : 1 ≤ h) (hU : z + 20 * Real.log T + S ^ 2 ≤ U) (hz : 1 ≤ z)
    (aux_sym_2439 : 0 ≤ q) (hq : Real.log q ≤ z) (hM1 : 1 ≤ M)
    (hM : Real.log M ≤ U - 20 * Real.log T - 2 * r') (hτ : h⁻¹ ≤ τ) (hY : n * Real.log Y ≤ Θ)
    (hn : 1 ≤ n) :
    ∃ Q₀ aux_sym_3342 : ℕ, 0 < Q₀ ∧ 0 < aux_sym_3342 ∧ M * T ^ 4 ≤ Q₀ ∧ 10 * Y ^ n * T ≤ τ * Q₀ ∧
      4 ^ r' * (r' + 1) * T ^ 10 * (Q₀ : ℝ) ≤ aux_sym_3342 ∧ q * T ^ 10 ≤ aux_sym_3342 ∧ Real.log aux_sym_3342 ≤ U := by
  obtain ⟨L, rfl⟩ : ∃ L, T = Real.exp L := ⟨Real.log T, (Real.exp_log (by linarith)).symm⟩
  obtain ⟨H, rfl⟩ : ∃ H, h = Real.exp H := ⟨Real.log h, (Real.exp_log (by linarith)).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = Real.exp m := ⟨Real.log M, (Real.exp_log (by linarith)).symm⟩
  simp only [Real.log_exp] at hU hM h_step_32202
  have hL : 0 ≤ L := by
    by_contra hneg
    have := Real.exp_lt_exp.mpr (lt_of_not_ge hneg)
    rw [Real.exp_zero] at this
    linarith
  have h_step_11541 : (11 : ℝ) ≤ Real.exp L := by linarith
  have h_step_42979 : (4 : ℝ) ≤ Real.exp L := by linarith
  have aux_sym_10652 : 4 * S ≤ S ^ 2 := by nlinarith
  have h4 : (4 : ℝ) ^ r' ≤ Real.exp (2 * r') := by
    have e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    calc (4 : ℝ) ^ r' ≤ Real.exp 2 ^ r' := pow_le_pow_left₀ (by norm_num) e2 r'
      _ = Real.exp (2 * r') := by rw [← Real.exp_nat_mul, mul_comm]
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp L := by nlinarith
  have h_step_29079 : Y ^ n ≤ Real.exp Θ := by
    rcases eq_or_ne Y 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact (Real.exp_pos _).le
    · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (n * Real.log Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hY
  have hqz : q ≤ Real.exp z := by
    rcases eq_or_lt_of_le aux_sym_2439 with h0 | h0
    · rw [← h0]; exact (Real.exp_pos _).le
    · calc q = Real.exp (Real.log q) := (Real.exp_log h0).symm
        _ ≤ Real.exp z := Real.exp_le_exp.mpr hq
  have h_step_36059 : (0 : ℝ) ≤ Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H := by positivity
  have h_step_37708 : Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H ≤
      (⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_11965 : (⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ : ℝ) <
      Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H + 1 := Nat.ceil_lt_add_one h_step_36059
  have h_step_55469 : 0 < Real.exp m * Real.exp L ^ 4 := by positivity
  have h_step_3163 : 0 < 10 * Real.exp Θ * Real.exp L * Real.exp H := by positivity
  set Q₀ : ℕ := ⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ with h_step_38679
  have h_step_20239 : (0 : ℝ) < Q₀ := by linarith
  have hA : (0 : ℝ) < 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 := by positivity
  have h_step_43385 : 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ ≤ 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 *
      (Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H + 1) :=
    mul_le_mul_of_nonneg_left h_step_11965.le hA.le
  have h_step_38262 : 0 ≤ q * Real.exp L ^ 10 := by positivity
  have aux_sym_799 : 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (Real.exp m * Real.exp L ^ 4)) ≤ Real.exp U := by
    calc 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (Real.exp m * Real.exp L ^ 4))
        ≤ Real.exp L * (Real.exp (2 * r') * Real.exp L * Real.exp L ^ 10 *
          (Real.exp (U - 20 * L - 2 * r') * Real.exp L ^ 4)) := by gcongr
      _ = Real.exp (U - 4 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
  have hb : 10 * Real.exp Θ * Real.exp L * Real.exp H + 1 ≤
      Real.exp L * (Real.exp Θ * Real.exp L * Real.exp H) := by
    have hp : 1 ≤ Real.exp Θ * Real.exp L * Real.exp H := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hH : 0 ≤ H := by
        by_contra hneg
        have := Real.exp_lt_exp.mpr (lt_of_not_ge hneg)
        rw [Real.exp_zero] at this
        linarith
      exact Real.one_le_exp (by linarith)
    have := mul_le_mul_of_nonneg_right h_step_11541 (le_trans zero_le_one hp)
    linarith
  have aux_sym_4050 : 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 *
      (10 * Real.exp Θ * Real.exp L * Real.exp H + 1)) ≤ Real.exp U := by
    calc 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (10 * Real.exp Θ * Real.exp L * Real.exp H + 1))
        ≤ Real.exp L * (Real.exp (2 * r') * Real.exp L * Real.exp L ^ 10 *
          (Real.exp L * (Real.exp Θ * Real.exp L * Real.exp H))) := by gcongr
      _ = Real.exp (2 * r' + Θ + H + 14 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
  have aux_sym_393 : 4 * (q * Real.exp L ^ 10) ≤ Real.exp U := by
    calc 4 * (q * Real.exp L ^ 10) ≤ Real.exp L * (Real.exp z * Real.exp L ^ 10) := by gcongr
      _ = Real.exp (z + 11 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by nlinarith)
  have aux_sym_4785 : (4 : ℝ) ≤ Real.exp U := le_trans h_step_42979 (Real.exp_le_exp.mpr (by nlinarith))
  have h_step_27813 : (0 : ℝ) ≤ 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10 := by positivity
  have h_step_3060 := Nat.le_ceil (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10)
  have h_step_40802 := Nat.ceil_lt_add_one h_step_27813
  set aux_sym_3342 : ℕ := ⌈4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10⌉₊ with h_step_31429
  have h_step_35098 : 0 < 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ := mul_pos hA h_step_20239
  have h_step_21742 : (0 : ℝ) < aux_sym_3342 := by linarith
  refine ⟨Q₀, aux_sym_3342, by exact_mod_cast h_step_20239, by exact_mod_cast h_step_21742, by linarith, ?_, by linarith,
    by linarith, ?_⟩
  · calc 10 * Y ^ n * Real.exp L ≤ 10 * Real.exp Θ * Real.exp L := by gcongr
      _ = (Real.exp H)⁻¹ * (10 * Real.exp Θ * Real.exp L * Real.exp H) := by
        rw [inv_mul_eq_div, eq_div_iff (Real.exp_pos H).ne']
      _ ≤ τ * Q₀ := mul_le_mul hτ (by linarith) h_step_3163.le (le_trans (by positivity) hτ)
  · rw [Real.log_le_iff_le_exp h_step_21742]
    linarith

theorem log_le_lem_170 {c : ℕ} (hc : 4000 ≤ c) {Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {z lo U h_step_38513 US zc δ δ₁ o e Λ : ℝ}
    (hN : aux_sym_25 h η β r k₀) (hR : AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ)
    {q M : ℕ} (hq : Real.log q ≤ z) (hz : 1 ≤ z) (hM1 : 1 ≤ M)
    (hM : Real.log M ≤ U - 20 * Real.log sc.T - 2 * aux_sym_637 β r) :
    ∃ Q₀ aux_sym_3342 : ℕ, 0 < Q₀ ∧ 0 < aux_sym_3342 ∧ (M : ℝ) * sc.T ^ 4 ≤ Q₀ ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ ∧
      4 ^ aux_sym_637 β r * (aux_sym_637 β r + 1) * sc.T ^ 10 * (Q₀ : ℝ) ≤ aux_sym_3342 ∧ (q : ℝ) * sc.T ^ 10 ≤ aux_sym_3342 ∧
      Real.log aux_sym_3342 ≤ U := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_36010 : (10 : ℝ) ≤ sc.T ^ (1 / 4000 : ℝ) := by
    have h1 : (10 : ℝ) ^ (4000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hR.env.aux_sym_4140.1
    have h2 : ((10 : ℝ) ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (10 : ℝ) = ((10 : ℝ) ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) := h2.symm
      _ ≤ sc.T ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hS2 : sc.T ^ (1 / 2000 : ℝ) = (sc.T ^ (1 / 4000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hST : (sc.T ^ (1 / 4000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← hS2]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_23845 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.fld_2346
  have h_step_30238 : Θ ≤ sc.T ^ (1 / 4000 : ℝ) := by
    rcases le_or_gt Θ 1 with h1 | h1
    · linarith
    · have h2 : Θ ^ (4000 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ h1.le hc) hR.env.fld_1300
      have h3 : (Θ ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_23845]; norm_num
      calc Θ = (Θ ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
        _ ≤ sc.T ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hh : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hR.env.aux_sym_10381
  have hU : z + 20 * Real.log sc.T + (sc.T ^ (1 / 4000 : ℝ)) ^ 2 ≤ U := by
    rw [← hS2]; exact hR.aux_sym_9825
  exact log_le_lem_60 sc.aux_sym_5686 h_step_36010 hST (le_trans hR.fld_2346 h_step_30238) h_step_23845 h_step_30238 hR.aux_sym_1510 hh hU hz
    (Nat.cast_nonneg _) hq (by exact_mod_cast hM1) hM hR.env.fld_2017 hR.env.log_fld_55 sc.aux_sym_1418

end aux_sym_10207.AuxNs200.AuxNs1530
