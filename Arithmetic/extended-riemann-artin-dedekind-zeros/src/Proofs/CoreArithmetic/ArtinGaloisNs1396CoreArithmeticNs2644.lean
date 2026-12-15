module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Proofs.CoreArithmetic.CoreArithmeticNs344CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1492CardLeMatrix

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396

structure CoreArithmeticNs2644 (A a aQ c₀ : ℝ) (c IsZmodLePred10 linearRecurrenceDef_38 : ℕ) (B C ConvexMeasureGenNs : ℝ) (d D g : ℕ) (x : ℝ) : Prop where
  two : 2 ≤ x
  artin_galois_le_lem_1160 : 100 ≤ x ^ c₀
  card : ∀ n K : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → 1 ≤ K → (K : ℝ) ≤ x ^ aQ →
    ((K * (50 * n + 1) * 2 ^ g * d : ℕ) : ℝ) * 2 ^ (g + 1) ≤ x ^ c₀
  matrix_linear_mem_lem_962 : (2 : ℝ) ^ g ≤ (x ^ c₀) ^ ((1 : ℝ) / 4)
  prop_fld_2322 : x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ g
  prop_fld_2068 : x ^ (-(2 * A + 8)) ≤ 1 / 50
  prop_fld_142 : x ^ aQ ≤ (x ^ c₀) ^ 7
  sqrt_le_fld : Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀)
  submoduleDef_50 : (D : ℝ) * x ^ 3 ≤ x ^ c₀
  log_le_fld_54 : Real.log x ≤ x ^ c₀
  CoreArithmeticNs2664 : C ≤ x
  prop_fld_760 : 50 * x ^ (0.9 : ℝ) + 1 ≤ x
  absDef_114 : x ^ a + 1 ≤ x ^ c
  core_arithmetic_le_lem_5916 : x ^ 3 ≤ x ^ c
  mod : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ lq : ℝ, lq ≤ 2 * x ^ 2 →
    lq + (2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * Real.log (⌈max ConvexMeasureGenNs 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * (g : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * Real.log (⌈max ConvexMeasureGenNs 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * Real.log (max ConvexMeasureGenNs 4) + 1) * n + Real.log x ^ 3
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ h_step_hyp_20608 : ℝ, h_step_hyp_20608 ≤ B * Real.log x → ∀ k : ℕ, (k : ℝ) ≤ x + 1 →
    k * h_step_hyp_20608 + 80 * c₀ * Real.log x ≤ x ^ 2
  log_le_fld_76 : ∀ logHeightFinrankDef_2 : ℝ, logHeightFinrankDef_2 ≤ B * Real.log x → 2 * logHeightFinrankDef_2 + 100 * c₀ * Real.log x ≤ x ^ c₀
  IsAbsExistsPred204 : ∀ h_step_hyp_20608 logHeightFinrankDef_2 h_le_hyp_13528 : ℝ, h_step_hyp_20608 ≤ B * Real.log x → logHeightFinrankDef_2 ≤ B * Real.log x → h_le_hyp_13528 ≤ B * Real.log x →
    ∀ k : ℕ, (k : ℝ) ≤ x + 1 → k * h_step_hyp_20608 + linearRecurrenceDef_38 * (logHeightFinrankDef_2 + (IsZmodLePred10 + 1) * h_le_hyp_13528) ≤ x ^ 2

theorem matrix_linear_le_lem_2140 (A a aQ h_exists_hyp_218 C ConvexMeasureGenNs : ℝ) (d D : ℕ) (hA : 0 ≤ A) (h_step_hyp_9172 : 0 ≤ ConvexMeasureGenNs) :
    ∃ c₀ : ℝ, h_exists_hyp_218 ≤ c₀ ∧ 0 < c₀ ∧ ∀ IsZmodLePred10 linearRecurrenceDef_38 : ℕ, ∃ c : ℕ, IsZmodLePred10 ≤ c ∧ (IsZmodLePred10 + 1) * linearRecurrenceDef_38 ≤ c ∧
      20 * (IsZmodLePred10 + 2) ≤ c ∧ 50 * c₀ ≤ c ∧ 1000 * (⌈100 * c₀⌉₊ + 2) ≤ c ∧
      ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
        CoreArithmeticNs2644 A a aQ c₀ c IsZmodLePred10 linearRecurrenceDef_38 B C ConvexMeasureGenNs d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
  open Filter Real ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396.CoreArithmeticNs2368 ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396.CoreArithmeticNs344
    ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396.CoreArithmeticNs1492 in
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max h_exists_hyp_218 0 + 8 * A + 40 + |aQ| := ⟨_, rfl⟩
  have hm := le_max_right h_exists_hyp_218 0
  have hm' := le_max_left h_exists_hyp_218 0
  have h_le_hyp_7376 := abs_nonneg aQ
  have h_eq_hyp_4944 := le_abs_self aQ
  have h_le_hyp_2116 : 8 * A + 40 ≤ c₀ := by linarith
  have h_eq_hyp_6320 : |aQ| + 40 ≤ c₀ := by linarith
  have hc0 : 0 < c₀ := by linarith
  refine ⟨c₀, by linarith, hc0, fun IsZmodLePred10 linearRecurrenceDef_38 => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = IsZmodLePred10 + (IsZmodLePred10 + 1) * linearRecurrenceDef_38 + 20 * (IsZmodLePred10 + 2) + ⌈50 * c₀⌉₊ +
      1000 * (⌈100 * c₀⌉₊ + 2) + ⌈|a|⌉₊ + 3 := ⟨_, rfl⟩
  have h_le_hyp_7904 : 50 * c₀ ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil (50 * c₀)
    have h2 : ((⌈50 * c₀⌉₊ : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈50 * c₀⌉₊ ≤ c)
    linarith
  have polynomial_rings_eq_lem_5864 : |a| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |a|
    have h2 : ((⌈|a|⌉₊ + 3 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : ⌈|a|⌉₊ + 3 ≤ c)
    push_cast at h2
    linarith
  refine ⟨c, by omega, by omega, by omega, h_le_hyp_7904, by omega, fun B => ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x : ℝ in atTop,
      CoreArithmeticNs2644 A a aQ c₀ c IsZmodLePred10 linearRecurrenceDef_38 B C ConvexMeasureGenNs d D (⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10) x := by
    filter_upwards [eventually_ge_atTop (2 ^ 11 : ℝ), eventually_ge_atTop C,
      eventually_ge_atTop (100 * Real.log (max ConvexMeasureGenNs 4) + 4),
      core_arithmetic_eventually_lem_82 100 c₀ hc0, core_arithmetic_eventually_lem_82 (D : ℝ) (c₀ - 3) (by linarith),
      core_arithmetic_eventually_lem_82 (2 ^ 23 * 51 * d : ℝ) (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))
        (by norm_num; linarith),
      core_arithmetic_eventually_lem_82 51 0.1 (by norm_num),
      core_arithmetic_le_lem_4180 1 c₀ hc0,
      core_arithmetic_le_lem_4180 (2 * |B| + 100 * c₀) c₀ hc0,
      core_arithmetic_le_lem_4180 (4 * |B|) 1 one_pos,
      core_arithmetic_le_lem_4180 (160 * c₀) 1 one_pos,
      core_arithmetic_le_lem_4180 (2 * ((linearRecurrenceDef_38 : ℝ) * ((IsZmodLePred10 : ℝ) + 2)) * |B|) 1 one_pos,
      core_arithmetic_le_lem_6466 (40 * ((2 * A + 7) / Real.log 2) * c₀)
        (2 * ((2 * A + 7) / Real.log 2) * Real.log 2 + 500 * c₀) (24 * Real.log 2),
      abs_le_lem_2108 1 3] with x hx hxC h_step_hyp_48178 h_le_hyp_11280 hD hcard h_le_hyp_14014 diff_on_diff_exists_lem_8 h_log_le_hyp_990 val_fld_3474 h_step_hyp_55790 matrix_eq_zero_lem_168 h_step_hyp_34564 val_fld_4420
    have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx
    rw [rpow_one] at val_fld_3474 h_step_hyp_55790 matrix_eq_zero_lem_168
    exact {
      two := hx2
      artin_galois_le_lem_1160 := h_le_hyp_11280
      card := fun n K hn1 hn _ hK => card_le_of_matrix_lem_2 A aQ c₀ x d n K hA hx1 hn1 hn hK hcard
      matrix_linear_mem_lem_962 := core_arithmetic_le_lem_1458 A c₀ x hA h_le_hyp_2116 hx
      prop_fld_2322 := core_arithmetic_le_lem_4226 A x hA hx
      prop_fld_2068 := core_arithmetic_le_lem_1766 A x hA hx
      prop_fld_142 := core_arithmetic_le_of_abs_lem_34 aQ c₀ x h_eq_hyp_6320 hx1
      sqrt_le_fld := sqrt_le_of_abs_lem_6 aQ c₀ x h_eq_hyp_6320 hx1
      submoduleDef_50 := core_arithmetic_le_lem_3864 c₀ x D hx1 hD
      log_le_fld_54 := by linarith
      CoreArithmeticNs2664 := hxC
      prop_fld_760 := core_arithmetic_le_lem_4138 x hx1 h_le_hyp_14014
      absDef_114 := core_arithmetic_le_of_abs_lem_54 a x c hx2 polynomial_rings_eq_lem_5864
      core_arithmetic_le_lem_5916 := pow_le_pow_right₀ hx1 (by omega)
      mod := fun n hn1 hn lq hlq => core_arithmetic_prop_lem_20 A c₀ ConvexMeasureGenNs x lq n hA hc0.le hx1 hn1 hn hlq h_step_hyp_34564 val_fld_4420 h_step_hyp_48178
      matrix_linear_mem_of_mvpoly_poly_lem_134 := fun h_step_hyp_20608 h_step_hyp_25244 k hk => polynomial_rings_le_lem_736 B c₀ x h_step_hyp_20608 k hx2 h_step_hyp_25244 hk val_fld_3474 h_step_hyp_55790
      log_le_fld_76 := fun logHeightFinrankDef_2 hlh => core_arithmetic_le_of_abs_lem_4 B c₀ x logHeightFinrankDef_2 hx1 hlh h_log_le_hyp_990
      IsAbsExistsPred204 := fun h_step_hyp_20608 logHeightFinrankDef_2 h_le_hyp_13528 h_step_hyp_25244 hlh h_norm_hyp_30 k hk =>
        core_arithmetic_le_of_abs_lem_52 B x h_step_hyp_20608 logHeightFinrankDef_2 h_le_hyp_13528 IsZmodLePred10 linearRecurrenceDef_38 k hx2 h_step_hyp_25244 hlh h_norm_hyp_30 hk val_fld_3474 matrix_eq_zero_lem_168 }
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp matrix_linear_eq_of_mvpoly_poly_lem_12
  exact ⟨x₁, hx₁⟩

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396
