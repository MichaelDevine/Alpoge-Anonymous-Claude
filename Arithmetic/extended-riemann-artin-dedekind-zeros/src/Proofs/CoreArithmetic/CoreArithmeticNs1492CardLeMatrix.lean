module

public import Proofs.CoreArithmetic.CoreArithmeticNs2368CoreArithmeticEventually

@[expose] public section

noncomputable section

open Filter Real ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396.CoreArithmeticNs2368

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396.CoreArithmeticNs1492

theorem card_le_of_matrix_lem_2 (A aQ c₀ x : ℝ) (d n K : ℕ) (hA : 0 ≤ A) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hK : (K : ℝ) ≤ x ^ aQ)
    (hC : (2 ^ 23 * 51 * d : ℝ) ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))) :
    ((K * (50 * n + 1) * 2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) * d : ℕ) : ℝ) *
      2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10 + 1) ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hG := core_arithmetic_le_lem_726 (2 * A + 7) x (by linarith) hx
  set g := ⌈(2 * A + 7) * logb 2 x⌉₊ + 10 with hg
  have hn' : (50 * (n : ℝ) + 1) ≤ 51 * x ^ (0.9 : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have p1 : 0 ≤ x ^ aQ := rpow_nonneg hx0.le _
  have p2 : 0 ≤ x ^ (0.9 : ℝ) := rpow_nonneg hx0.le _
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ 2 ^ g := by positivity
  have s1 : (K : ℝ) * (50 * n + 1) ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) :=
    mul_le_mul hK hn' (by positivity) p1
  have s2 : (K : ℝ) * (50 * n + 1) * 2 ^ g ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) :=
    mul_le_mul s1 hG witt_subspace_eq_lem_336 (mul_nonneg p1 (by positivity))
  have witt_subspace_eq_lem_2272 : (K : ℝ) * (50 * n + 1) * 2 ^ g * d ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d :=
    mul_le_mul_of_nonneg_right s2 (by positivity)
  have witt_subspace_eq_lem_3180 : (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d * (2 * (2 ^ 11 * x ^ (2 * A + 7))) :=
    mul_le_mul witt_subspace_eq_lem_2272 (by linarith) (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg p1 (by positivity)) (by positivity)) (by positivity))
  have e : x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7) =
      x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
    rw [rpow_add hx0 (aQ + 0.9 + (2 * A + 7)), rpow_add hx0 (aQ + 0.9), rpow_add hx0 aQ]
  have combinatorics_graph_eq_lem_5482 : 0 ≤ x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := rpow_nonneg hx0.le _
  push_cast
  calc (K : ℝ) * (50 * n + 1) * 2 ^ g * d * 2 ^ (g + 1)
      = (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) := by ring
    _ ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d *
        (2 * (2 ^ 11 * x ^ (2 * A + 7))) := witt_subspace_eq_lem_3180
    _ = (2 ^ 23 * 51 * d) * (x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7)) := by ring
    _ ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7))) *
        x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hC combinatorics_graph_eq_lem_5482
    _ = x ^ c₀ := by rw [← rpow_add hx0, sub_add_cancel]

theorem core_arithmetic_prop_lem_20 (A c₀ ConvexMeasureGenNs x lq : ℝ) (n : ℕ) (hA : 0 ≤ A) (hc : 0 ≤ c₀) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hlq : lq ≤ 2 * x ^ 2)
    (h_step_hyp_34564 : 40 * ((2 * A + 7) / log 2) * c₀ * log x ^ 2 +
      (2 * ((2 * A + 7) / log 2) * log 2 + 500 * c₀) * log x + 24 * log 2 ≤ log x ^ 3)
    (val_fld_4420 : 1 * log x ^ 3 ≤ x) (h_eq_hyp_6070 : 100 * log (max ConvexMeasureGenNs 4) + 4 ≤ x) :
    lq + (2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * log (⌈max ConvexMeasureGenNs 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * log (⌈max ConvexMeasureGenNs 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * log (max ConvexMeasureGenNs 4) + 1) * n + log x ^ 3 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have h_le_hyp_9894 : (4 : ℝ) ≤ max ConvexMeasureGenNs 4 := le_max_right _ _
  have h_log_le_hyp_124 : 0 < log (max ConvexMeasureGenNs 4) := log_pos (by linarith)
  have hS : 1 ≤ x ^ c₀ := one_le_rpow hx hc
  have hy1 : 1 ≤ (x ^ c₀) ^ 20 := one_le_pow₀ hS
  have h_le_hyp_8008 : 1 ≤ max ConvexMeasureGenNs 4 ^ (50 * n) := one_le_pow₀ (by linarith)
  have hy2 : 1 ≤ max ConvexMeasureGenNs 4 ^ (50 * n) * (x ^ c₀) ^ 30 :=
    one_le_mul_of_one_le_of_one_le h_le_hyp_8008 (one_le_pow₀ hS)
  have val_fld_5822 : log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ log 2 + 20 * c₀ * log x := by
    have := log_le_lem_1424 _ hy1
    rw [Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have h_le_hyp_8724 := core_arithmetic_le_lem_5534 _ hy1
  have val_fld_6406 : log (⌈max ConvexMeasureGenNs 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      log 2 + 50 * n * log (max ConvexMeasureGenNs 4) + 30 * c₀ * log x := by
    have := log_le_lem_1424 _ hy2
    rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hg := core_arithmetic_le_lem_888 (2 * A + 7) x (by linarith) hx
  set u := (2 * A + 7) / log 2 with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (log_nonneg one_le_two)
  set g : ℝ := ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) with h_step_hyp_50890
  have prod : g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ (u * log x + 11) * (log 2 + 20 * c₀ * log x) :=
    mul_le_mul hg val_fld_5822 h_le_hyp_8724 (by positivity)
  have expand : 2 * ((u * log x + 11) * (log 2 + 20 * c₀ * log x)) =
      40 * u * c₀ * log x ^ 2 + (2 * u * log 2 + 440 * c₀) * log x + 22 * log 2 := by ring
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsum : 2 * g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
      2 * log (⌈max ConvexMeasureGenNs 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      (100 * log (max ConvexMeasureGenNs 4) + 1) * n + log x ^ 3 := by
    nlinarith
  refine ⟨?_, hsum⟩
  have h_step_hyp_52048 : x ^ (0.9 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hx (show (0.9 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have hnx : (100 * log (max ConvexMeasureGenNs 4) + 1) * n ≤ (100 * log (max ConvexMeasureGenNs 4) + 1) * x :=
    mul_le_mul_of_nonneg_left (le_trans hn h_step_hyp_52048) (by linarith)
  have hx2 : (100 * log (max ConvexMeasureGenNs 4) + 2) * x ≤ (100 * log (max ConvexMeasureGenNs 4) + 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hx3 : (100 * log (max ConvexMeasureGenNs 4) + 4) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right h_eq_hyp_6070 (by positivity)
  have matrix_linear_eq_lem_9940 : x * x ^ 2 = x ^ 3 := by ring
  linarith

theorem polynomial_rings_le_lem_736 (B c₀ x h_step_hyp_20608 : ℝ) (k : ℕ) (hx : 2 ≤ x) (h_step_hyp_25244 : h_step_hyp_20608 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hc : 160 * c₀ * log x ≤ x) :
    k * h_step_hyp_20608 + 80 * c₀ * log x ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := by positivity
  have h1 : h_step_hyp_20608 ≤ |B| * log x := le_trans h_step_hyp_25244 (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h_step_hyp_30772 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have h2 : (k : ℝ) * h_step_hyp_20608 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left h1 core_arithmetic_exists_lem_758
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk h_step_hyp_30772
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  nlinarith

theorem core_arithmetic_le_of_abs_lem_4 (B c₀ x logHeightFinrankDef_2 : ℝ) (hx : 1 ≤ x) (hlh : logHeightFinrankDef_2 ≤ B * log x)
    (h : (2 * |B| + 100 * c₀) * log x ≤ x ^ c₀) : 2 * logHeightFinrankDef_2 + 100 * c₀ * log x ≤ x ^ c₀ := by
  have hL : 0 ≤ log x := log_nonneg hx
  have h1 : logHeightFinrankDef_2 ≤ |B| * log x := le_trans hlh (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  nlinarith

theorem core_arithmetic_le_of_abs_lem_52 (B x h_step_hyp_20608 logHeightFinrankDef_2 h_le_hyp_13528 : ℝ) (IsZmodLePred10 linearRecurrenceDef_38 k : ℕ) (hx : 2 ≤ x) (h_step_hyp_25244 : h_step_hyp_20608 ≤ B * log x)
    (hlh : logHeightFinrankDef_2 ≤ B * log x) (h_norm_hyp_30 : h_le_hyp_13528 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (matrix_eq_zero_lem_168 : 2 * ((linearRecurrenceDef_38 : ℝ) * ((IsZmodLePred10 : ℝ) + 2)) * |B| * log x ≤ x) :
    k * h_step_hyp_20608 + linearRecurrenceDef_38 * (logHeightFinrankDef_2 + (IsZmodLePred10 + 1) * h_le_hyp_13528) ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := by positivity
  have h_lt_hyp_1466 : (0 : ℝ) ≤ linearRecurrenceDef_38 := by positivity
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ (IsZmodLePred10 : ℝ) + 1 := by positivity
  have h_step_hyp_30772 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have up : ∀ y : ℝ, y ≤ B * log x → y ≤ |B| * log x := fun y hy =>
    le_trans hy (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h2 : (k : ℝ) * h_step_hyp_20608 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left (up _ h_step_hyp_25244) core_arithmetic_exists_lem_758
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk h_step_hyp_30772
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  have h5 : logHeightFinrankDef_2 + (IsZmodLePred10 + 1) * h_le_hyp_13528 ≤ |B| * log x + (IsZmodLePred10 + 1) * (|B| * log x) :=
    add_le_add (up _ hlh) (mul_le_mul_of_nonneg_left (up _ h_norm_hyp_30) h_ne_zero_hyp_604)
  have core_arithmetic_eq_lem_23628 : (linearRecurrenceDef_38 : ℝ) * (logHeightFinrankDef_2 + (IsZmodLePred10 + 1) * h_le_hyp_13528) ≤ linearRecurrenceDef_38 * (|B| * log x + (IsZmodLePred10 + 1) * (|B| * log x)) :=
    mul_le_mul_of_nonneg_left h5 h_lt_hyp_1466
  nlinarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396.CoreArithmeticNs1492
