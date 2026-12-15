module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open AnalyticZeroFree PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_le_lem_1594 (sc : CoreArithmeticNs3364) :
    coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 6 / sc.T ^ 2 := by
  have val_fld_2864 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_prime_mem_hyp_6 : 0 < sc.T := by linarith
  have he := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have hτ : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
  have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    rw [div_le_iff₀ h_prime_mem_hyp_6]
    calc sc.e ≤ 1 / sc.T := he1
      _ = 1 / sc.T ^ 2 * sc.T := by field_simp
  have h_le_hyp_3114 : sc.τ ≤ 1 / sc.T ^ 8 := by
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := hτ
      _ ≤ (1 / sc.T ^ 2) ^ 4 := by gcongr
      _ = 1 / sc.T ^ 8 := by ring
  have h_ne_zero_hyp_2010 : (sc.T ^ 10)⁻¹ ≤ 1 / sc.T ^ 8 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [pow_pos h_prime_mem_hyp_6 8, pow_le_pow_left₀ (by norm_num) val_fld_2864 2]
  set x := 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by positivity
  have h_le_hyp_7894 : x ≤ 4 / sc.T ^ 8 := by rw [hx]; linarith [show 4 / sc.T ^ 8 = 2 * (1 / sc.T ^ 8) + 2 * (1 / sc.T ^ 8) by ring]
  have h_eq_hyp_7790 : 4 / sc.T ^ 8 ≤ 1 / sc.T ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos h_prime_mem_hyp_6 2, pow_le_pow_left₀ (by norm_num) val_fld_2864 6, show sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 by ring]
  have hx2 : x ≤ 1 / sc.T ^ 2 := h_le_hyp_7894.trans h_eq_hyp_7790
  have h12 : x ≤ 1 / 2 := hx2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hu : x ≤ 2 * (2 / sc.T ^ 2) ^ 4 := by
    refine h_le_hyp_7894.trans ?_
    rw [show 2 * (2 / sc.T ^ 2) ^ 4 = 32 / sc.T ^ 8 by ring]
    gcongr; norm_num
  have h_step_hyp_16180 : x * sc.T ≤ √x := by
    have hs : √x ≤ 1 / sc.T := by
      rw [Real.sqrt_le_left (by positivity)]
      calc x ≤ 1 / sc.T ^ 2 := hx2
        _ = (1 / sc.T) ^ 2 := by ring
    have hsx : √x * √x = x := Real.mul_self_sqrt hx0
    have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, hsx]
      _ ≤ √x * 1 := by
          gcongr
          calc √x * sc.T ≤ 1 / sc.T * sc.T := by gcongr
            _ = 1 := by field_simp
      _ = √x := mul_one _
  have := core_arithmetic_le_lem_862 hx0 (by positivity) h12 hu h_step_hyp_16180
  linarith [show 3 * (2 / sc.T ^ 2) = 6 / sc.T ^ 2 by ring]

theorem core_arithmetic_le_lem_2720 (sc : CoreArithmeticNs3364) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    ∃ y : ℝ, 0 < y ∧ 51 ≤ y ∧ y ^ 9 = sc.T ∧ sc.T ^ (1 / 1000 : ℝ) ≤ y ∧ ConvexMeasureNs1482.tendstoDef sc 2 = y⁻¹ := by
  have val_fld_2864 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_prime_mem_hyp_6 : 0 < sc.T := by linarith
  refine ⟨sc.T ^ (1 / 9 : ℝ), by positivity, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h_eq_hyp_32 : (sc.T ^ (1 / 9 : ℝ)) ^ 9 < (51 : ℝ) ^ 9 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_prime_mem_hyp_6.le] at h_eq_hyp_32
    norm_num at h_eq_hyp_32
    have h1 := hT.1
    have h2 : (2334165173090451 : ℝ) < 10 ^ 5000 :=
      lt_of_lt_of_le (by norm_num : (2334165173090451 : ℝ) < 10 ^ 16) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact lt_irrefl _ ((h_eq_hyp_32.trans h2).trans_le h1)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h_prime_mem_hyp_6.le, show (1 / 9 : ℝ) * ((9 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · unfold ConvexMeasureNs1482.tendstoDef
    rw [show -((1 / 3 : ℝ) ^ 2) = -(1 / 9) by norm_num, Real.rpow_neg h_prime_mem_hyp_6.le]

theorem core_arithmetic_le_lem_3220 (sc : CoreArithmeticNs3364) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {n m : ℕ} (hnm : n ≤ m) (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (n : ℝ) * (50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) ≤ ConvexMeasureNs1482.tendstoDef sc 2 * √(m : ℝ) := by
  obtain ⟨y, hy0, h_step_hyp_41520, h_le_hyp_13756, h_step_hyp_56996, h_sum_hyp_8⟩ := core_arithmetic_le_lem_2720 sc hT
  have val_fld_2864 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_prime_mem_hyp_6 : 0 < sc.T := by linarith
  have h_le_hyp_14474 : (120 : ℝ) ≤ sc.T := by nlinarith [h_step_hyp_41520, h_le_hyp_13756, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 51) h_step_hyp_41520 9]
  have he1 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have hf := core_arithmetic_le_lem_1594 sc
  have hδ : 50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 51 / sc.T := by
    have h2 : 120 / sc.T ^ 2 ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ (by positivity) h_prime_mem_hyp_6]; nlinarith
    have : 20 * (6 / sc.T ^ 2) = 120 / sc.T ^ 2 := by ring
    have h3 : 50 * (1 / sc.T) + 1 / sc.T = 51 / sc.T := by ring
    nlinarith
  have prop_fld_1244 : 0 ≤ 50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
    have := sc.polynomial_rings_lt_lem_40
    have : 0 ≤ coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have h_step_hyp_32508 : (m : ℝ) ≤ y := hm.trans h_step_hyp_56996
  have hsq : 1 ≤ √(m : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hm1
  have key : (m : ℝ) * (51 / sc.T) ≤ y⁻¹ := by
    rw [← h_le_hyp_13756]
    have hy1 : (1 : ℝ) ≤ y := by linarith
    calc (m : ℝ) * (51 / y ^ 9) ≤ y * (y / y ^ 9) := by gcongr
      _ = 1 / y ^ 7 := by field_simp
      _ ≤ 1 / y := by
          apply one_div_le_one_div_of_le hy0
          calc y = y ^ 1 := (pow_one y).symm
            _ ≤ y ^ 7 := pow_le_pow_right₀ hy1 (by norm_num)
      _ = y⁻¹ := one_div y
  rw [h_sum_hyp_8]
  calc (n : ℝ) * (50 * sc.e + 20 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      ≤ (m : ℝ) * (51 / sc.T) := by gcongr
    _ ≤ y⁻¹ := key
    _ = y⁻¹ * 1 := (mul_one _).symm
    _ ≤ y⁻¹ * √(m : ℝ) := by gcongr

theorem core_arithmetic_le_of_card_lem_18 {Pl : Type} [Fintype Pl] [DecidableEq Pl] {β : towerBound → Pl → Fin 3} (hβ : Loc β) (sc : CoreArithmeticNs3364)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) : H β ≤ sc.G := by
  obtain ⟨y, hy0, h_step_hyp_41520, h_le_hyp_13756, h_step_hyp_56996, -⟩ := core_arithmetic_le_lem_2720 sc hT
  refine (log_card_sum_le_lem_20 hβ).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_log_le_hyp_540 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hyT : 2 * y ≤ sc.T := by
    rw [← h_le_hyp_13756]
    calc 2 * y ≤ y * y := by nlinarith
      _ = y ^ 2 := by ring
      _ ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  calc (Fintype.card Pl : ℝ) * Real.log 3 ≤ y * 2 := by
        gcongr
        · exact hPl.trans h_step_hyp_56996
    _ ≤ sc.T := by linarith
    _ ≤ sc.G := sc.polynomial_rings_le_lem_1844

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
