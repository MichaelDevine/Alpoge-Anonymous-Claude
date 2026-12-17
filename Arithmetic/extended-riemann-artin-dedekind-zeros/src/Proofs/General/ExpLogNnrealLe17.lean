module

public import Proofs.Topology.ZmodFilterExp
public import Proofs.General.LogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem exp_le_of_log_lem_20 {c : ℕ} {Θ y : ℝ} (hΘ : 100 ≤ Θ) (hy : y ≤ c * Real.log Θ + 2) :
    Real.exp y ≤ Θ ^ (c + 1) := by
  have h_step_23845 : 0 < Θ := by linarith
  have aux_sym_5187 : Real.exp 2 ≤ Θ := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  calc Real.exp y ≤ Real.exp (c * Real.log Θ + 2) := Real.exp_le_exp.mpr hy
    _ = Θ ^ c * Real.exp 2 := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h_step_23845]
    _ ≤ Θ ^ c * Θ := by gcongr
    _ = Θ ^ (c + 1) := (pow_succ Θ c).symm

theorem aux_le_lem_500 {Θ : ℝ} (hΘ : 2 ≤ Θ) (n : ℕ) : (n : ℝ) ≤ Θ ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) n
  rw [add_sub_cancel] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem log_le_lem_412 : ∀ c₀ c : ℕ, ∃ c' : ℕ, ∀ (ce : ℕ) (B x : ℝ) (sc : AuxStruct286) (h η Θ : ℝ) (hh : 0 < h) (hη : 0 < η)
    (aux_sym_600 : η ≤ 1 / 50) (i₀ aux_sym_2565 : ℕ), AuxNs4777.LogStruct9 ce c' B x sc h → c₀ ≤ ce → aux_sym_7357.auxDef_12108 sc → 100 ≤ Θ →
    Θ ^ c' ≤ sc.T → η⁻¹ ≤ Θ → (i₀ : ℝ) * η ≤ c * Real.log Θ + 1 → aux_sym_2565 = ⌈Real.log 2 / η⌉₊ →
    AuxNs1240 c₀ sc (Base.expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565) ∧ aux_sym_4585 c sc (Base.expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565) sc.T ∧
      ((Base.expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565).β * sc.T) ^ c ≤ sc.G := by
  intro c₀ c
  refine ⟨c₀ + c + 6, ?_⟩
  intro ce B x sc h η Θ hh hη aux_sym_600 i₀ aux_sym_2565 hS hce _ hΘ aux_sym_7601 h_step_16228 hi₀ h_step_22961
  obtain ⟨g, hg⟩ : ∃ g, g = Base.expDef_50 h η hh hη aux_sym_600 i₀ aux_sym_2565 := ⟨_, rfl⟩
  rw [← hg]
  have hβ : g.β = h * Real.exp (-((i₀ : ℝ) * η)) := by rw [hg]; rfl
  have h_step_18697 : g.K = i₀ + aux_sym_2565 := by rw [hg]; rfl
  have h_step_27380 : g.η = η := by rw [hg]; rfl
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_2671 : ∀ n, n ≤ c₀ + c + 6 → Θ ^ n ≤ sc.T := fun n hn =>
    (pow_le_pow_right₀ h_step_36657 hn).trans aux_sym_7601
  have aux_sym_5417 : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
  have h_step_39531 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos h_step_23845).trans (by linarith)
  have h_step_11120 : 0 < η⁻¹ := inv_pos.mpr hη
  have aux_sym_7560 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have h_step_42120 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hE : Real.exp (i₀ * η) ≤ sc.T :=
    (exp_le_of_log_lem_20 hΘ (by linarith)).trans (h_step_2671 (c + 1) (by omega))
  have h_step_29238 : (aux_sym_2565 : ℝ) < Real.log 2 / η + 1 := by
    rw [h_step_22961]; exact Nat.ceil_lt_add_one (div_nonneg h_step_42120 hη.le)
  have h_step_51205 : (aux_sym_2565 : ℝ) * η ≤ 1 := by
    have h1 : (aux_sym_2565 : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right h_step_29238 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h1
    linarith
  have h_step_39235 : (aux_sym_2565 : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * η⁻¹ := mul_le_mul_of_nonneg_right (by linarith) h_step_11120.le
        _ ≤ Θ := by linarith
    linarith
  have hi : (i₀ : ℝ) ≤ (c * Θ + 1) * Θ := by
    have h1 : (i₀ : ℝ) = (i₀ * η) * η⁻¹ := by field_simp
    have h2 : (c : ℝ) * Real.log Θ + 1 ≤ c * Θ + 1 := by
      have := Nat.cast_nonneg (α := ℝ) c
      nlinarith
    rw [h1]
    exact mul_le_mul (hi₀.trans h2) h_step_16228 h_step_11120.le (by positivity)
  have hK : (g.K : ℝ) ≤ sc.T := by
    rw [h_step_18697]
    push_cast
    have hc := aux_le_lem_500 (by linarith : (2 : ℝ) ≤ Θ) (c + 3)
    push_cast at hc
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h3 : (i₀ : ℝ) + aux_sym_2565 ≤ (c + 3) * Θ ^ 2 := by nlinarith
    calc (i₀ : ℝ) + aux_sym_2565 ≤ (c + 3) * Θ ^ 2 := h3
      _ ≤ Θ ^ (c + 3) * Θ ^ 2 := by gcongr
      _ = Θ ^ (c + 5) := by rw [← pow_add]
      _ ≤ sc.T := h_step_2671 (c + 5) (by omega)
  have h_step_27655 : Real.exp (g.K * g.η) ≤ sc.T := by
    rw [h_step_18697, h_step_27380]
    push_cast
    refine (exp_le_of_log_lem_20 hΘ ?_).trans (h_step_2671 (c + 1) (by omega))
    nlinarith
  have h_step_36435 : 1 ≤ h * sc.T := by
    have : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans hS.fld_2143
    nlinarith
  have h_step_51269 : g.β ≤ h := by
    rw [hβ]
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Nat.cast_nonneg (α := ℝ) i₀; nlinarith
    nlinarith
  have h_step_45884 : ∀ d, d ≤ c₀ + c + 6 → (g.β * sc.T) ^ d ≤ (h * sc.T) ^ (c₀ + c + 6) := by
    intro d hd
    calc (g.β * sc.T) ^ d ≤ (h * sc.T) ^ d :=
          pow_le_pow_left₀ (mul_nonneg g.fld_2271.le aux_sym_4786.le) (by nlinarith) d
      _ ≤ (h * sc.T) ^ (c₀ + c + 6) := pow_le_pow_right₀ h_step_36435 hd
  have h_step_10817 : ∀ d, d + 1 ≤ c₀ + c + 6 → aux_sym_4585 d sc g sc.T := by
    intro d hd
    unfold aux_sym_4585
    refine ⟨hK, h_step_27655, ?_, (h_step_45884 d (by omega)).trans hS.aux_sym_4805, (h_step_45884 d (by omega)).trans hS.fld_1990,
      hS.fld_1650, ?_, hS.aux_sym_3345⟩
    · rw [hβ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc sc.T ^ d * Real.exp (i₀ * η) ≤ sc.T ^ d * sc.T := by gcongr
        _ = sc.T ^ (d + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ (c₀ + c + 6) := pow_le_pow_right₀ aux_sym_9572 hd
        _ ≤ h := hS.fld_2143
    · have hinv : (sc.T ^ (c₀ + c + 6))⁻¹ ≤ (sc.T ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
      intro P hP
      obtain ⟨h1, h2⟩ := hS.thin P hP
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  refine ⟨?_, h_step_10817 c (by omega), (h_step_45884 c (by omega)).trans hS.fld_2759⟩
  unfold AuxNs1240
  refine ⟨⟨?_, ?_⟩, h_step_10817 c₀ (by omega)⟩
  · rw [hS.aux_sym_3761]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hce)
  · rw [hβ, mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (i₀ * η) ≤ h⁻¹ * sc.T := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.fld_2550

end aux_sym_10207.AuxNs259
