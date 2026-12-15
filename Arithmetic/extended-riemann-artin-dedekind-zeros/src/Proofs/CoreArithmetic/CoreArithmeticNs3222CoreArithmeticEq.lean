module
public import Proofs.CoreArithmetic.CoreArithmeticNs3222Base

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222
namespace Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

theorem core_arithmetic_eq_lem_2322 : T ^ (1 / 1000 : ℝ) = s ^ 100 := by rw [b.mvpoly_poly_submodule_eventually_lem]; norm_num
theorem core_arithmetic_eq_lem_18942 : T ^ (1 / 2000 : ℝ) = s ^ 50 := by rw [b.mvpoly_poly_submodule_eventually_lem]; norm_num
theorem log_le_lem_1086 : T ^ (1 / 4000 : ℝ) = s ^ 25 := by rw [b.mvpoly_poly_submodule_eventually_lem]; norm_num

theorem exp_eventually_lem_18 {U z M' : ℝ} (val_fld_4958 : T ^ (1 / 1000 : ℝ) / 32 ≤ U) (polynomial_rings_le_lem_644 : U ≤ T ^ (1 / 1000 : ℝ) / 2)
    (hz : z ≤ h_step_hyp_47426) (hM' : M' ≤ Θ) :
    3 * (n : ℝ) * Real.log Y ≤ T ^ (1 / 2000 : ℝ) ∧ U + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      z + 20 * Real.log T + T ^ (1 / 2000 : ℝ) ≤ U ∧ Real.log h ≤ T ^ (1 / 4000 : ℝ) ∧
      3 * (n : ℝ) * Real.log Y + 2 * T ^ (1 / 4000 : ℝ) + 40 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      M' ≤ T ^ (1 / 100000 : ℝ) ∧ 3 * (n : ℝ) * Real.log Y ≤ h_step_hyp_47426 ^ 2 := by
  rw [b.core_arithmetic_eq_lem_2322] at val_fld_4958 polynomial_rings_le_lem_644 ⊢
  rw [b.core_arithmetic_eq_lem_18942, b.log_le_lem_1086, ← b.prop_fld_662]
  have h_le_hyp_15186 := b.coreArithmeticDef_1150
  have hL := b.log_le_lem_772
  have h_mem_hyp_3464 := b.prop_fld_1494
  have h_le_hyp_1522 := b.prop_fld_430
  have h_le_hyp_2356 : Θ ^ 2 ≤ s := b.core_arithmetic_le_lem_5556 (by norm_num)
  have h_le_hyp_10286 : Θ ^ 1 ≤ s := b.core_arithmetic_le_lem_5556 (by norm_num)
  have hs := b.core_arithmetic_le_lem_2346
  have h_le_hyp_7904 : s ≤ s ^ 50 := b.core_arithmetic_le_lem_892 (by norm_num)
  have h_le_hyp_6742 : s ≤ s ^ 25 := b.core_arithmetic_le_lem_892 (by norm_num)
  have h_step_hyp_3714 : s ^ 100 = s ^ 50 * s ^ 50 := by ring
  have h_step_hyp_33152 : s ^ 100 = s ^ 25 * s ^ 75 := by ring
  have h_log_le_hyp_1190 : 100 * s ≤ s ^ 75 := b.core_arithmetic_le_lem_5860 (by norm_num)
  have h_le_hyp_11576 : 100 * s ≤ s ^ 50 := b.core_arithmetic_le_lem_5860 (by norm_num)
  have hsq : 43 * Θ ≤ s := by nlinarith
  have hlh : Real.log h ≤ h_step_hyp_47426 := b.log_le_lem_208.trans b.log_le_lem_906
  have p1 : 100 * s ^ 50 ≤ s ^ 100 := by rw [h_step_hyp_3714]; nlinarith
  have p2 : 100 * s ^ 25 ≤ s ^ 100 := by rw [h_step_hyp_33152]; nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem core_arithmetic_le_lem_104 {R o rr r M z CombinatoricsGraphNs366 ρ : ℝ} (h_step_hyp_14068 : 0 ≤ R) (h_step_hyp_12692 : R ≤ Θ) (h_le_hyp_1724 : 0 ≤ o) (h_le_hyp_1830 : o ≤ 1) (h_lt_hyp_2170 : 0 ≤ rr)
    (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hM1 : 1 ≤ M) (h_card_le_hyp_364 : M ≤ Θ) (h_step_hyp_21172 : 0 ≤ z) (hz : z ≤ h_step_hyp_47426)
    (h_step_hyp_39844 : |CombinatoricsGraphNs366| ≤ K) (hρ : ρ = rr + 2 * r) :
    CombinatoricsGraphNs366 * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + CombinatoricsGraphNs366 * Real.sqrt (rr + 1) * (o + 1) ≤
        12 * K * Θ ^ 4 ∧
      CombinatoricsGraphNs366 * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) ≤ T ∧ 1 ≤ ρ ∧ ρ ≤ 3 * Θ := by
  have h_mem_hyp_3464 := b.prop_fld_1494
  have h_le_hyp_1522 := b.prop_fld_430
  have hΘ := b.core_arithmetic_le_lem_686
  have hL := b.log_le_lem_772
  have val_fld_5668 := b.log_exp_le_lem_138
  have hn := b.inj_le_lem_42
  have hK := b.prop_fld_420
  have h_le_hyp_9086 := b.core_arithmetic_le_lem_522
  have h_step_hyp_57098 : Real.sqrt (M * z + 1) ≤ M * z + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) h_step_hyp_21172]
  have h_step_hyp_56404 : Real.sqrt (rr + 1) ≤ rr + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h_ne_zero_hyp_434 : M * z ≤ Θ * Θ := mul_le_mul h_card_le_hyp_364 (hz.trans h_le_hyp_1522) h_step_hyp_21172 (by linarith)
  have hP0 : 0 ≤ R + 1 + Real.sqrt (M * z + 1) * Real.log T := by positivity
  have hP : R + 1 + Real.sqrt (M * z + 1) * Real.log T ≤ 4 * Θ ^ 3 := by
    have h1 : Real.sqrt (M * z + 1) * Real.log T ≤ (Θ * Θ + 1) * Θ :=
      mul_le_mul (h_step_hyp_57098.trans (by linarith)) (hL.trans h_le_hyp_1522) (by linarith) (by positivity)
    nlinarith
  have h_ne_zero_hyp_604 : 0 ≤ Real.sqrt (rr + 1) * (o + 1) := by positivity
  have hQ : Real.sqrt (rr + 1) * (o + 1) ≤ 4 * Θ := by
    have := mul_le_mul (h_step_hyp_56404.trans (by linarith : rr + 1 ≤ 2 * Θ)) (by linarith : o + 1 ≤ 2) (by linarith)
      (by linarith)
    linarith
  have norm_le_lem_480 : rr + 1 ≤ 2 * Θ := by linarith
  have h_le_hyp_10326 : 1 ≤ ρ := by rw [hρ]; linarith
  have h_le_hyp_9498 : ρ ≤ 3 * Θ := by
    rw [hρ]; have : (r : ℝ) ≤ h_step_hyp_47426 := hrn.trans hn
    linarith
  have hX := mul_le_mul hP norm_le_lem_480 (by linarith) (by positivity)
  have h_le_hyp_2756 : CombinatoricsGraphNs366 ≤ K := (le_abs_self CombinatoricsGraphNs366).trans h_step_hyp_39844
  refine ⟨?_, ?_, h_le_hyp_10326, h_le_hyp_9498⟩
  · have e1 : CombinatoricsGraphNs366 * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + CombinatoricsGraphNs366 * Real.sqrt (rr + 1) * (o + 1) =
        CombinatoricsGraphNs366 * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) := by ring
    rw [e1]
    have h0 : 0 ≤ (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1) := by
      positivity
    calc CombinatoricsGraphNs366 * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1))
        ≤ K * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) :=
          mul_le_mul_of_nonneg_right h_le_hyp_2756 h0
      _ ≤ K * (4 * Θ ^ 3 * (2 * Θ) + 4 * Θ) := by gcongr
      _ ≤ 12 * K * Θ ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Θ) (by norm_num : 1 ≤ 4)]
  · have e1 : CombinatoricsGraphNs366 * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) =
        CombinatoricsGraphNs366 * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := by ring
    rw [e1]
    have h0 : 0 ≤ ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)) := by positivity
    have core_arithmetic_eq_lem_23628 : Θ ^ 7 ≤ T := (b.core_arithmetic_le_lem_5556 (by norm_num)).trans b.log_le_lem_1548
    calc CombinatoricsGraphNs366 * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)))
        ≤ K * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := mul_le_mul_of_nonneg_right h_le_hyp_2756 h0
      _ ≤ Θ * (3 * Θ * (4 * Θ ^ 3 * (2 * Θ))) := by gcongr
      _ = 24 * Θ ^ 6 := by ring
      _ ≤ Θ ^ 7 := by nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 6]
      _ ≤ T := core_arithmetic_eq_lem_23628

theorem core_arithmetic_eventually_lem {A ρ : ℝ} (h_le_hyp_10326 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hA : A ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 2) :
    (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 ∧ (⌈A⌉₊ : ℝ) ≤ h * T := by
  have hh := b.core_arithmetic_le_lem_2842
  have hK := b.prop_fld_420
  have h_le_hyp_9086 := b.core_arithmetic_le_lem_522
  have hΘ := b.core_arithmetic_le_lem_686
  have h1 : (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 := by
    rcases le_or_gt A 0 with h_ne_zero_hyp_1368 | h_ne_zero_hyp_1368
    · rw [Nat.ceil_eq_zero.mpr h_ne_zero_hyp_1368]; push_cast
      have h0 : 0 ≤ h * ρ * (K * Θ ^ 4) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by positivity))
      nlinarith
    · linarith [Nat.ceil_lt_add_one h_ne_zero_hyp_1368.le]
  refine ⟨h1, h1.trans ?_⟩
  have h7 : Θ ^ 7 ≤ T := (b.core_arithmetic_le_lem_5556 (by norm_num)).trans b.log_le_lem_1548
  have h2 : 7 / 5 * ρ * (12 * K * Θ ^ 4) + 3 ≤ Θ ^ 7 := by
    have : 7 / 5 * ρ * (12 * K * Θ ^ 4) ≤ 7 / 5 * (3 * Θ) * (12 * Θ * Θ ^ 4) := by gcongr
    have h_eq_hyp_5750 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
    have core_arithmetic_eq_lem_23628 : 1 ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hΘ (by positivity : (0:ℝ) ≤ Θ ^ 6)]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h7) (by linarith : (0:ℝ) ≤ h)]

end Base

namespace Base

variable {T h Y h_step_hyp_47426 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_hyp_47426 Θ η s c K n)
include b

theorem core_arithmetic_le_lem_4628 {ρ rr D : ℝ} (h_le_hyp_10326 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (h_lt_hyp_2170 : 0 ≤ rr) (h_eq_hyp_2206 : rr ≤ h_step_hyp_47426) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) : ρ * (rr + 1) ^ 2 * D ≤ h * T ^ 2 / 10 ^ 10 := by
  have hΘ := b.core_arithmetic_le_lem_686
  have h_le_hyp_1522 := b.prop_fld_430
  have hh := b.core_arithmetic_le_lem_2842
  have norm_le_lem_480 : rr + 1 ≤ 2 * Θ := by linarith [b.prop_fld_1494]
  have h1 : ρ * (rr + 1) ^ 2 ≤ 12 * Θ ^ 3 := by
    calc ρ * (rr + 1) ^ 2 ≤ (3 * Θ) * (2 * Θ) ^ 2 := by gcongr
      _ = 12 * Θ ^ 3 := by ring
  have h_step_hyp_48100 : Θ ^ 10 ≤ T := (b.core_arithmetic_le_lem_5556 (by norm_num)).trans b.log_le_lem_1548
  have core_arithmetic_eq_lem_23628 : (10 : ℝ) ^ 10 * 12 ≤ Θ ^ 6 := by
    calc (10 : ℝ) ^ 10 * 12 ≤ 100 ^ 6 := by norm_num
      _ ≤ Θ ^ 6 := by gcongr
  have h2 : 12 * Θ ^ 4 * 10 ^ 10 ≤ T ^ 2 := by
    have e : Θ ^ 10 = Θ ^ 4 * Θ ^ 6 := by ring
    have h3 : Θ ^ 10 * Θ ^ 10 ≤ T * T := mul_le_mul h_step_hyp_48100 h_step_hyp_48100 (by positivity) (by linarith [b.artin_galois_le_lem_1846])
    have h4 : 12 * Θ ^ 4 * 10 ^ 10 ≤ Θ ^ 10 := by
      rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 4]
    have h5 : Θ ^ 10 ≤ Θ ^ 10 * Θ ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    nlinarith
  have h0 : 0 ≤ ρ * (rr + 1) ^ 2 := by positivity
  calc ρ * (rr + 1) ^ 2 * D ≤ 12 * Θ ^ 3 * (h * Θ) := mul_le_mul h1 hD hD0 (by positivity)
    _ = h * (12 * Θ ^ 4 * 10 ^ 10) / 10 ^ 10 := by ring
    _ ≤ h * T ^ 2 / 10 ^ 10 := by gcongr

theorem sum_mem_of_val_lem {z : ℝ} (hz : z ≤ h_step_hyp_47426) :
    z ≤ T ^ (1 / 1000 : ℝ) ∧ z + 2 * (n : ℝ) * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) := by
  rw [b.core_arithmetic_eq_lem_2322]
  have hn := b.inj_le_lem_42
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_ne_zero_hyp_608 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hΘ := b.core_arithmetic_le_lem_686
  have h_le_hyp_1522 := b.prop_fld_430
  have h2 : Θ ^ 2 ≤ s := b.core_arithmetic_le_lem_5556 (by norm_num)
  have h_le_hyp_11280 : s ≤ s ^ 100 := b.core_arithmetic_le_lem_892 (by norm_num)
  have hn2 : 2 * (n : ℝ) * Real.log 2 ≤ 2 * h_step_hyp_47426 := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  constructor <;> nlinarith

theorem log_le_of_abs_lem_20 {C : ℝ} {E : ℕ} (hC : |C| ≤ K) (hE : 2 * n ≤ E) : T ^ C ≤ (2 : ℝ) ^ E := by
  refine b.abelian_heights_le_lem_58 ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h_exp_le_hyp_114 : (2 * n : ℝ) ≤ E := by exact_mod_cast hE
  have h1 : C * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by linarith [b.log_exp_le_lem_138])
  have h2 := mul_le_mul h_exp_le_hyp_114 hl (by norm_num) (by positivity)
  linarith [b.log_le_lem_616]

theorem core_arithmetic_le_lem_4112 {M' z : ℝ} (h_ne_zero_hyp_1564 : 0 ≤ M') (hM' : M' ≤ Θ) (h_step_hyp_21172 : 0 ≤ z) (hz : z ≤ h_step_hyp_47426) :
    M' * z ≤ T ^ (1 / 1000 : ℝ) ∧ M' * z ≤ T ^ (1 / 2000 : ℝ) := by
  rw [b.core_arithmetic_eq_lem_2322, b.core_arithmetic_eq_lem_18942]
  have h1 : M' * z ≤ Θ * Θ := mul_le_mul hM' (hz.trans b.prop_fld_430) h_step_hyp_21172 (by linarith [b.core_arithmetic_le_lem_686])
  have h2 : Θ ^ 2 ≤ s := b.core_arithmetic_le_lem_5556 (by norm_num)
  have e : Θ ^ 2 = Θ * Θ := by ring
  exact ⟨by nlinarith [b.core_arithmetic_le_lem_892 (k := 100) (by norm_num)], by nlinarith [b.core_arithmetic_le_lem_892 (k := 50) (by norm_num)]⟩

end Base

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs3222
