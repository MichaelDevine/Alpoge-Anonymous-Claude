module

public import Proofs.Topology.EventuallyFilterLogLe8

@[expose] public section

noncomputable section

open Filter Real aux_sym_10207.AuxNs214.AuxNs3179.EventuallyFilterNs3

namespace aux_sym_10207.AuxNs214.AuxNs3179.FilterLogNs3

theorem aux_lem_451 (A aQ c₀ x : ℝ) (d n K : ℕ) (hA : 0 ≤ A) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hK : (K : ℝ) ≤ x ^ aQ)
    (hC : (2 ^ 23 * 51 * d : ℝ) ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))) :
    ((K * (50 * n + 1) * 2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) * d : ℕ) : ℝ) *
      2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10 + 1) ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hG := aux_le_lem_1015 (2 * A + 7) x (by linarith) hx
  set g := ⌈(2 * A + 7) * logb 2 x⌉₊ + 10 with hg
  have hn' : (50 * (n : ℝ) + 1) ≤ 51 * x ^ (0.9 : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have p1 : 0 ≤ x ^ aQ := rpow_nonneg hx0.le _
  have p2 : 0 ≤ x ^ (0.9 : ℝ) := rpow_nonneg hx0.le _
  have aux_sym_838 : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have aux_sym_1323 : (0 : ℝ) ≤ 2 ^ g := by positivity
  have s1 : (K : ℝ) * (50 * n + 1) ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) :=
    mul_le_mul hK hn' (by positivity) p1
  have s2 : (K : ℝ) * (50 * n + 1) * 2 ^ g ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) :=
    mul_le_mul s1 hG aux_sym_1323 (mul_nonneg p1 (by positivity))
  have aux_sym_7098 : (K : ℝ) * (50 * n + 1) * 2 ^ g * d ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d :=
    mul_le_mul_of_nonneg_right s2 (by positivity)
  have aux_sym_9858 : (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d * (2 * (2 ^ 11 * x ^ (2 * A + 7))) :=
    mul_le_mul aux_sym_7098 (by linarith) (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg p1 (by positivity)) (by positivity)) (by positivity))
  have e : x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7) =
      x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
    rw [rpow_add hx0 (aQ + 0.9 + (2 * A + 7)), rpow_add hx0 (aQ + 0.9), rpow_add hx0 aQ]
  have aux_sym_9551 : 0 ≤ x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := rpow_nonneg hx0.le _
  push_cast
  calc (K : ℝ) * (50 * n + 1) * 2 ^ g * d * 2 ^ (g + 1)
      = (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) := by ring
    _ ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d *
        (2 * (2 ^ 11 * x ^ (2 * A + 7))) := aux_sym_9858
    _ = (2 ^ 23 * 51 * d) * (x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7)) := by ring
    _ ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7))) *
        x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hC aux_sym_9551
    _ = x ^ c₀ := by rw [← rpow_add hx0, sub_add_cancel]

theorem log_le_lem_4 (A c₀ aux_sym_995 x lq : ℝ) (n : ℕ) (hA : 0 ≤ A) (hc : 0 ≤ c₀) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hlq : lq ≤ 2 * x ^ 2)
    (h_step_30468 : 40 * ((2 * A + 7) / log 2) * c₀ * log x ^ 2 +
      (2 * ((2 * A + 7) / log 2) * log 2 + 500 * c₀) * log x + 24 * log 2 ≤ log x ^ 3)
    (aux_sym_7299 : 1 * log x ^ 3 ≤ x) (h_step_34892 : 100 * log (max aux_sym_995 4) + 4 ≤ x) :
    lq + (2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * log (⌈max aux_sym_995 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * log (⌈max aux_sym_995 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * log (max aux_sym_995 4) + 1) * n + log x ^ 3 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have h_step_35330 : (4 : ℝ) ≤ max aux_sym_995 4 := le_max_right _ _
  have h_step_5770 : 0 < log (max aux_sym_995 4) := log_pos (by linarith)
  have hS : 1 ≤ x ^ c₀ := one_le_rpow hx hc
  have hy1 : 1 ≤ (x ^ c₀) ^ 20 := one_le_pow₀ hS
  have h_step_28705 : 1 ≤ max aux_sym_995 4 ^ (50 * n) := one_le_pow₀ (by linarith)
  have hy2 : 1 ≤ max aux_sym_995 4 ^ (50 * n) * (x ^ c₀) ^ 30 :=
    one_le_mul_of_one_le_of_one_le h_step_28705 (one_le_pow₀ hS)
  have aux_sym_9572 : log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ log 2 + 20 * c₀ * log x := by
    have := log_le_lem_768 _ hy1
    rw [Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have h_step_31187 := log_le_lem_712 _ hy1
  have aux_sym_10464 : log (⌈max aux_sym_995 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      log 2 + 50 * n * log (max aux_sym_995 4) + 30 * c₀ * log x := by
    have := log_le_lem_768 _ hy2
    rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hg := log_le_lem_107 (2 * A + 7) x (by linarith) hx
  set u := (2 * A + 7) / log 2 with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (log_nonneg one_le_two)
  set g : ℝ := ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) with h_step_45057
  have prod : g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ (u * log x + 11) * (log 2 + 20 * c₀ * log x) :=
    mul_le_mul hg aux_sym_9572 h_step_31187 (by positivity)
  have expand : 2 * ((u * log x + 11) * (log 2 + 20 * c₀ * log x)) =
      40 * u * c₀ * log x ^ 2 + (2 * u * log 2 + 440 * c₀) * log x + 22 * log 2 := by ring
  have h_step_14462 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsum : 2 * g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
      2 * log (⌈max aux_sym_995 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      (100 * log (max aux_sym_995 4) + 1) * n + log x ^ 3 := by
    nlinarith
  refine ⟨?_, hsum⟩
  have h_step_46093 : x ^ (0.9 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hx (show (0.9 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have hnx : (100 * log (max aux_sym_995 4) + 1) * n ≤ (100 * log (max aux_sym_995 4) + 1) * x :=
    mul_le_mul_of_nonneg_left (le_trans hn h_step_46093) (by linarith)
  have hx2 : (100 * log (max aux_sym_995 4) + 2) * x ≤ (100 * log (max aux_sym_995 4) + 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hx3 : (100 * log (max aux_sym_995 4) + 4) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right h_step_34892 (by positivity)
  have aux_sym_7858 : x * x ^ 2 = x ^ 3 := by ring
  linarith

theorem aux_lem_12693 (B c₀ x h_step_18226 : ℝ) (k : ℕ) (hx : 2 ≤ x) (h_step_22339 : h_step_18226 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hc : 160 * c₀ * log x ≤ x) :
    k * h_step_18226 + 80 * c₀ * log x ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have aux_sym_6142 : (0 : ℝ) ≤ k := by positivity
  have h1 : h_step_18226 ≤ |B| * log x := le_trans h_step_22339 (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h_step_27164 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have h2 : (k : ℝ) * h_step_18226 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left h1 aux_sym_6142
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk h_step_27164
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  nlinarith

theorem log_le_lem_38 (B c₀ x aux_sym_2211 : ℝ) (hx : 1 ≤ x) (hlh : aux_sym_2211 ≤ B * log x)
    (h : (2 * |B| + 100 * c₀) * log x ≤ x ^ c₀) : 2 * aux_sym_2211 + 100 * c₀ * log x ≤ x ^ c₀ := by
  have hL : 0 ≤ log x := log_nonneg hx
  have h1 : aux_sym_2211 ≤ |B| * log x := le_trans hlh (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  nlinarith

theorem le_of_log_lem_48 (B x h_step_18226 aux_sym_2211 h_step_48776 : ℝ) (aux_sym_5078 aux_sym_2291 k : ℕ) (hx : 2 ≤ x) (h_step_22339 : h_step_18226 ≤ B * log x)
    (hlh : aux_sym_2211 ≤ B * log x) (h_step_10141 : h_step_48776 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (aux_sym_5952 : 2 * ((aux_sym_2291 : ℝ) * ((aux_sym_5078 : ℝ) + 2)) * |B| * log x ≤ x) :
    k * h_step_18226 + aux_sym_2291 * (aux_sym_2211 + (aux_sym_5078 + 1) * h_step_48776) ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have aux_sym_6142 : (0 : ℝ) ≤ k := by positivity
  have h_step_35628 : (0 : ℝ) ≤ aux_sym_2291 := by positivity
  have h_step_17208 : (0 : ℝ) ≤ (aux_sym_5078 : ℝ) + 1 := by positivity
  have h_step_27164 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have up : ∀ y : ℝ, y ≤ B * log x → y ≤ |B| * log x := fun y hy =>
    le_trans hy (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h2 : (k : ℝ) * h_step_18226 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left (up _ h_step_22339) aux_sym_6142
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk h_step_27164
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  have h5 : aux_sym_2211 + (aux_sym_5078 + 1) * h_step_48776 ≤ |B| * log x + (aux_sym_5078 + 1) * (|B| * log x) :=
    add_le_add (up _ hlh) (mul_le_mul_of_nonneg_left (up _ h_step_10141) h_step_17208)
  have aux_sym_10106 : (aux_sym_2291 : ℝ) * (aux_sym_2211 + (aux_sym_5078 + 1) * h_step_48776) ≤ aux_sym_2291 * (|B| * log x + (aux_sym_5078 + 1) * (|B| * log x)) :=
    mul_le_mul_of_nonneg_left h5 h_step_35628
  nlinarith

end aux_sym_10207.AuxNs214.AuxNs3179.FilterLogNs3
