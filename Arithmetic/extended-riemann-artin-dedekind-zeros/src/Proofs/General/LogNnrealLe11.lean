module

public import Proofs.Measure.MeasureIntegralZmodDefs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.LogNnrealNs2

theorem log_le_lem_19 {S aux_sym_9563 T z L : ℝ} (k : ℕ) (hS : 100 ≤ S) (hN1 : 1 ≤ aux_sym_9563) (h_step_38920 : aux_sym_9563 ≤ T)
    (hT : Real.log T ≤ z) (hz : z ≤ S) (h_step_14704 : 1 ≤ L) (hL : L ≤ 2 * S ^ 7) :
    2000 * (L * (2 * aux_sym_9563 * S ^ k + 2)) * Real.log (2 * (L * (2 * aux_sym_9563 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤
      aux_sym_9563 * S ^ (2 * k + 30) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_55572 : (1 : ℝ) ≤ S ^ k := one_le_pow₀ hS1
  have h_step_36010 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hA : L * (2 * aux_sym_9563 * S ^ k + 2) ≤ 8 * aux_sym_9563 * S ^ (k + 7) := by
    have h1 : 2 * aux_sym_9563 * S ^ k + 2 ≤ 4 * aux_sym_9563 * S ^ k := by nlinarith
    calc L * (2 * aux_sym_9563 * S ^ k + 2) ≤ (2 * S ^ 7) * (4 * aux_sym_9563 * S ^ k) := by gcongr
      _ = 8 * aux_sym_9563 * S ^ (k + 7) := by ring
  have h_step_37854 : 1 ≤ L * (2 * aux_sym_9563 * S ^ k + 2) := by
    have h2 : (1 : ℝ) ≤ 2 * aux_sym_9563 * S ^ k + 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ aux_sym_9563) (by linarith : (0 : ℝ) ≤ S ^ k)]
    exact one_le_mul_of_one_le_of_one_le h_step_14704 h2
  have hx : 2 * (L * (2 * aux_sym_9563 * S ^ k + 2)) / (S ^ 10)⁻¹ ≤ 16 * aux_sym_9563 * S ^ (k + 17) := by
    rw [div_inv_eq_mul]
    calc 2 * (L * (2 * aux_sym_9563 * S ^ k + 2)) * S ^ 10 ≤ 2 * (8 * aux_sym_9563 * S ^ (k + 7)) * S ^ 10 := by gcongr
      _ = 16 * aux_sym_9563 * S ^ (k + 17) := by ring
  have hx1 : 1 ≤ 2 * (L * (2 * aux_sym_9563 * S ^ k + 2)) / (S ^ 10)⁻¹ := by
    rw [div_inv_eq_mul]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * (L * (2 * aux_sym_9563 * S ^ k + 2)) / (S ^ 10)⁻¹) := Real.log_nonneg hx1
  have aux_sym_5417 : Real.log (2 * (L * (2 * aux_sym_9563 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ Real.log (16 * aux_sym_9563 * S ^ (k + 17)) :=
    Real.log_le_log (by linarith) hx
  have h_step_11388 : Real.log (16 * aux_sym_9563 * S ^ (k + 17)) = Real.log 16 + Real.log aux_sym_9563 + ((k : ℝ) + 17) * Real.log S := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have h_step_26518 : Real.log 16 ≤ S := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have h_step_8977 : Real.log aux_sym_9563 ≤ S := (Real.log_le_log (by linarith) h_step_38920).trans (hT.trans hz)
  have h_step_34078 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_40973 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_51966 : Real.log (2 * (L * (2 * aux_sym_9563 * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ ((k : ℝ) + 19) * S := by
    have : ((k : ℝ) + 17) * Real.log S ≤ ((k : ℝ) + 17) * S := mul_le_mul_of_nonneg_left h_step_34078 (by linarith)
    linarith
  have hk : ((k : ℝ) + 19) ≤ S ^ (k + 19) := by
    have h2 : ((k + 19 : ℕ) : ℝ) < 2 ^ (k + 19) := by exact_mod_cast Nat.lt_two_pow_self
    calc (k : ℝ) + 19 = ((k + 19 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 ^ (k + 19) := h2.le
      _ ≤ S ^ (k + 19) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have aux_sym_6639 : (16000 : ℝ) ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  calc 2000 * (L * (2 * aux_sym_9563 * S ^ k + 2)) * Real.log (2 * (L * (2 * aux_sym_9563 * S ^ k + 2)) / (S ^ 10)⁻¹)
      ≤ 2000 * (8 * aux_sym_9563 * S ^ (k + 7)) * (S ^ (k + 19) * S) := by
        gcongr
        exact h_step_51966.trans (mul_le_mul_of_nonneg_right hk (by linarith))
    _ = 16000 * (aux_sym_9563 * S ^ (2 * k + 27)) := by ring
    _ ≤ S ^ 3 * (aux_sym_9563 * S ^ (2 * k + 27)) := by gcongr
    _ = aux_sym_9563 * S ^ (2 * k + 30) := by ring

theorem aux_le_lem_10613 {S M aux_sym_9563 β : ℝ} (h_step_24413 h_step_40579 : ℕ) (h_step_4953 : 100 ≤ S) (aux_sym_6804 : 0 ≤ aux_sym_9563) (hNM : aux_sym_9563 ≤ M)
    (h_step_10953 : 1 ≤ β) :
    2 * M * β * S ^ h_step_24413 + 2 * aux_sym_9563 * β * S ^ h_step_40579 + aux_sym_9563 * S ^ (2 * h_step_40579 + 30) ≤
      2 * M * β * S ^ (h_step_24413 + 2 * h_step_40579 + 33) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have aux_sym_5406 : ∀ m, m + 1 ≤ h_step_24413 + 2 * h_step_40579 + 33 → S ^ m * 100 ≤ S ^ (h_step_24413 + 2 * h_step_40579 + 33) := fun m hm =>
    calc S ^ m * 100 ≤ S ^ m * S := mul_le_mul_of_nonneg_left h_step_4953 (pow_nonneg hS0.le m)
      _ = S ^ (m + 1) := (pow_succ S m).symm
      _ ≤ S ^ (h_step_24413 + 2 * h_step_40579 + 33) := pow_le_pow_right₀ hS1 hm
  have h_step_45916 : 0 < β := by linarith
  have aux_sym_7333 : 0 ≤ M := aux_sym_6804.trans hNM
  have h_step_42289 : 0 ≤ M * β := mul_nonneg aux_sym_7333 h_step_45916.le
  have h_step_11470 : 0 ≤ aux_sym_9563 * β := mul_nonneg aux_sym_6804 h_step_45916.le
  have hP0 : 0 ≤ S ^ (h_step_24413 + 2 * h_step_40579 + 33) := pow_nonneg hS0.le _
  have p1 := mul_le_mul_of_nonneg_left (aux_sym_5406 h_step_24413 (by omega)) h_step_42289
  have p2 := mul_le_mul_of_nonneg_left (aux_sym_5406 h_step_40579 (by omega)) h_step_11470
  have aux_sym_838 := mul_le_mul_of_nonneg_left (aux_sym_5406 (2 * h_step_40579 + 30) (by omega)) aux_sym_6804
  have aux_sym_2364 := mul_le_mul_of_nonneg_right hNM (mul_nonneg h_step_45916.le hP0)
  have h_step_46803 : aux_sym_9563 ≤ M * β := hNM.trans (le_mul_of_one_le_right aux_sym_7333 h_step_10953)
  have aux_sym_7726 := mul_le_mul_of_nonneg_right h_step_46803 hP0
  have aux_sym_8279 := mul_nonneg h_step_42289 hP0
  linarith

theorem aux_le_lem_6700 {Λ M β S : ℝ} (h_step_4953 : 100 ≤ S) (hE : 0 ≤ Λ * M * β) :
    Λ * M * β / S ^ 4 + 4 * (Λ * M * β / S ^ 4) + 48 * (Λ * M * β / S ^ 8) + 2 * (Λ * M * β / S ^ 5) ≤
      Λ * M * β / S ^ 3 := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hu : 0 ≤ Λ * M * β / S ^ 3 := div_nonneg hE (pow_nonneg hS0.le 3)
  have aux_sym_2075 : ∀ k : ℕ, 4 ≤ k → Λ * M * β / S ^ k ≤ Λ * M * β / S ^ 3 / 100 := fun k hk => by
    rw [div_div]
    apply div_le_div_of_nonneg_left hE (by positivity)
    calc S ^ 3 * 100 ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left h_step_4953 (pow_nonneg hS0.le 3)
      _ = S ^ 4 := by ring
      _ ≤ S ^ k := pow_le_pow_right₀ hS1 hk
  linarith [aux_sym_2075 4 le_rfl, aux_sym_2075 5 (by norm_num), aux_sym_2075 8 (by norm_num)]

end aux_sym_10207.LogNnrealNs2

end
