module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExistsPred56
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSqrtExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1242
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLogPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumExistsPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart59
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticLe
public import Proofs.CoreArithmetic.ConvexMeasureNs1482CoreArithmeticLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart16
public import Proofs.CoreArithmetic.CoreArithmeticNs1366BlaschkeZeroCount

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_3276 (h : IsLogExistsPred56 L) : IsLogSqrtExistsPred L := by
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀ + 45, ?_⟩
  intro w ω β S G CoreArithmeticNs428 z lam Y n B N k q _ hreg prop_fld_2202 h_step_hyp_14172 hL2 h_finrank_le_hyp_28 h_eq_hyp_4060 h_step_hyp_25244 val_fld_2436 h_le_hyp_1628 hnS h_le_hyp_12420 h_mem_hyp_4330 artin_galois_exists_lem_838 h_eq_hyp_1020 h_eq_hyp_7112 h_eq_hyp_5914 matrix_linear_eq_lem_13028 hqz
    h_step_hyp_3496
  have h_step_hyp_12894 := hreg.1
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := h_step_hyp_12894.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have he0 : (0 : ℝ) ≤ 1 / (2 * (B : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · intro X hX
    have h0 : (fun (_ : Nat.Primes) (_ : Unit) => card_exists_lem_2 (convexMeasureDef_92 k lam) (1 / (2 * (B : ℝ))) 0) = 0 := by
      funext P u
      exact ConvexMeasureNs150.convex_measure_eq_zero_lem_788 _ _
    rw [h0]
    exact (w.artin_galois_prop_lem_682 ω hS0.le n _).mono (by simp) (by simp)
  have h_le_hyp_7852 : (1 : ℝ) ≤ S ^ (c₀ + 45) := one_le_pow₀ hS1
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := h_le_hyp_7852.trans h_mem_hyp_4330
  have core_arithmetic_exists_lem_758 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have h_step_hyp_19120 : S ^ (c₀ + 45) ≤ ((k : ℝ) * S) ^ (c₀ + 45) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left hS0.le schemes_curves_mem_lem_272) _
  have ht : S ^ (c₀ + 45) ≤ lam / k := h_step_hyp_19120.trans artin_galois_exists_lem_838
  have h_le_hyp_11608 : 0 < lam := by
    by_contra hneg
    push Not at hneg
    have : lam / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith [pow_pos hS0 (c₀ + 45)]
  have h_step_hyp_20636 : lam / k ≤ lam := div_le_self h_le_hyp_11608.le schemes_curves_mem_lem_272
  have h_step_hyp_15894 : S ^ (c₀ + 45) ≤ lam := ht.trans h_step_hyp_20636
  have h_le_hyp_9244 : (1 : ℝ) ≤ lam := h_le_hyp_7852.trans h_step_hyp_15894
  have h_le_hyp_15122 : lam ≤ Y := (le_self_pow₀ h_le_hyp_9244 (by omega)).trans h_eq_hyp_1020
  have h_sum_eq_hyp_14 : S ^ (c₀ + 45) ≤ Y := h_step_hyp_15894.trans h_le_hyp_15122
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := h_le_hyp_9244.trans h_le_hyp_15122
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by linarith
  have core_arithmetic_eq_lem_17526 : (k : ℝ) * (lam / k) = lam := mul_div_cancel₀ lam (by linarith)
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    have := ω.artin_galois_eq_of_sum_lem_26
    rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at this
    norm_num at this
  have hfq : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (h_eq_hyp_5914 ()).2
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have h_mem_hyp_3346 : ∀ P ∈ ω.S, (P : ℝ) ^ n ≤ q := by
    intro P hP
    have h1 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * S ^ 20 by linarith) h1
    linarith [hfq P hP]
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.prop_fld_2172 P₀ hP₀
    exact (one_le_pow₀ (by linarith)).trans (h_mem_hyp_3346 P₀ hP₀)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith
  have h_ideal_hyp_96 : S ^ 20 ≤ (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ 4 * (P₀ : ℝ) ^ n := by
      have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.prop_fld_2172 P₀ hP₀
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ (P₀ : ℕ) by linarith) (n := n)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ S ^ 20)
    linarith [hfq P₀ hP₀]
  have h_mem_hyp_1558 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ z := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast (P.2.pos)
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) (h_mem_hyp_3346 P hP)).trans hqz
  have h_le_hyp_11598 : 20 * Real.log S ≤ z := by
    rw [show (20 : ℝ) * Real.log S = Real.log (S ^ 20) by rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log (by positivity) h_ideal_hyp_96).trans hqz
  have h_le_hyp_1506 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.prop_fld_2172 P₀ hP₀
  have h_log_le_hyp_434 : 1 ≤ Real.log (P₀ : ℕ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_log_hyp_372 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le hS0]
    linarith [Real.exp_one_lt_d9]
  have h_step_hyp_31808 : (Y : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast (CombinatoricsGraphNs232.ArtinGaloisNs718.core_arithmetic_exists_lem_36 w h_step_hyp_14172 P₀ hP₀).1.le
  have h_log_hyp_74 : Real.log Y ≤ Real.log (P₀ : ℕ) := Real.log_le_log h_mem_hyp_2608 h_step_hyp_31808
  have h_le_hyp_15186 : (n : ℝ) * Real.log Y ≤ z :=
    (mul_le_mul_of_nonneg_left h_log_hyp_74 (Nat.cast_nonneg _)).trans (h_mem_hyp_1558 P₀ hP₀)
  have hnz : (n : ℝ) ≤ z := by
    have h1 := h_mem_hyp_1558 P₀ hP₀
    have h2 := mul_le_mul_of_nonneg_left h_log_le_hyp_434 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h_le_hyp_14726 : 9 ≤ n := by omega
  have h_le_hyp_6214 : (9 : ℝ) ≤ n := by exact_mod_cast h_le_hyp_14726
  have h_log_le_hyp_1142 : ((c₀ + 45 : ℕ) : ℝ) * Real.log S ≤ Real.log Y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_sum_eq_hyp_14
  have h_le_hyp_2132 : (360 : ℝ) ≤ z := by
    have h_eq_hyp_5498 : (40 : ℝ) ≤ ((c₀ + 45 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) c₀]
    have h1 := mul_le_mul h_eq_hyp_5498 h_log_hyp_372 (by norm_num) (by positivity)
    have h2 : (40 : ℝ) ≤ Real.log Y := by linarith
    have h3 := mul_le_mul h_le_hyp_6214 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hsq : (360 : ℝ) ≤ Real.sqrt S := by linarith
  have h_sum_le_hyp_136 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_le_hyp_10414 : Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.sqrt S by linarith) (Real.sqrt_nonneg S)
    linarith
  have h_sqrt_le_hyp_48 : 360 * Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg S)
    linarith
  have h_log_le_hyp_976 : Real.log Y ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (Real.log_nonneg h_le_hyp_11368)
    linarith
  have h_mem_hyp_2592 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := le_trans (le_trans (by linarith) (le_self_pow₀ hS1 (show c₀ + 45 ≠ 0 by omega))) h_sum_eq_hyp_14
    exact_mod_cast this
  set CoreArithmeticNs3504 : ℕ := max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊ with h_le_hyp_12796
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hmax : (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := le_max_right _ _
  have hpow2 : 2 ≤ (2 * Y) ^ (n + 6) := by
    calc 2 ≤ 2 * Y := by omega
      _ ≤ (2 * Y) ^ (n + 6) := Nat.le_self_pow (by omega) _
  have h_le_hyp_10994 : 2 ≤ CoreArithmeticNs3504 := by
    calc 2 ≤ max q ((2 * Y) ^ (n + 6)) := hpow2.trans hmax
      _ ≤ CoreArithmeticNs3504 := Nat.le_mul_of_pos_right _ hceil
  have : NeZero (Y * CoreArithmeticNs3504) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have h_le_hyp_10084 : (2 * Y) ^ (n + 6) ≤ Y * CoreArithmeticNs3504 := by
    calc (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := hmax
      _ ≤ CoreArithmeticNs3504 := Nat.le_mul_of_pos_right _ hceil
      _ ≤ Y * CoreArithmeticNs3504 := Nat.le_mul_of_pos_left _ (by omega)
  have h_le_hyp_6210 : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_10084
  have h_log_hyp_112 : Real.log ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) ≤ 7 * z :=
    ConvexMeasureNs150.log_le_lem_1272 hS1 (by omega) (by exact_mod_cast polynomial_rings_eq_lem_774) (by omega) hnz h_le_hyp_15186 hqz h_le_hyp_11598
  have h_le_hyp_8964 : (1 : ℝ) ≤ ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) := by
    have : 1 ≤ Y * CoreArithmeticNs3504 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact_mod_cast this
  have h_log_le_hyp_1076 : 0 ≤ Real.log ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) := Real.log_nonneg h_le_hyp_8964
  have h_step_hyp_59736 : (Fintype.card w.D : ℝ) * Real.log ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) ≤ S / 2 :=
    CoreArithmeticNs1366.blaschke_zero_count_mul_log_le_log_bound (Nat.cast_nonneg _) w.val_fld_6436.convex_measure_le_lem_1108 w.val_fld_6436.hundred hreg.2.2 h_log_le_hyp_1076 h_log_hyp_112 h_step_hyp_3496
  have h_step_hyp_62604 : (q : ℝ) * S ^ 20 ≤ ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) := by
    have h1 : (q : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h2 : S ^ 20 ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (1 : ℝ) ≤ Y := h_le_hyp_11368
    rw [h_le_hyp_12796]
    push_cast
    have h4 : (0 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (q : ℝ) * S ^ 20 ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (by positivity) h4
      _ ≤ (Y : ℝ) * (((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h3
      _ = _ := by push_cast; ring
  have h_step_hyp_25426 : w.ArtinGaloisNs1154 ω S n (fun _ : Unit => Y * CoreArithmeticNs3504) := by
    intro _
    refine ⟨by linarith, fun P hP => ?_⟩
    calc 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := hfq P hP
      _ ≤ q * S ^ 20 := le_mul_of_one_le_right polynomial_rings_eq_lem_1442.le h_le_hyp_4048
      _ ≤ _ := h_step_hyp_62604
  have hinv : (S ^ (c₀ + 45))⁻¹ ≤ (S ^ c₀)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
  have h_step_hyp_25912 : w.ArtinGaloisNs718 ω Y (S ^ c₀)⁻¹ := CombinatoricsGraphNs232.ArtinGaloisNs718.mono w hinv h_step_hyp_14172
  have h_le_hyp_11210 : S ^ c₀ ≤ S ^ (c₀ + 45) := pow_le_pow_right₀ hS1 (by omega)
  have h_le_hyp_7716 : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
  have hBS : (B : ℝ) ≤ S := by linarith
  have h_le_hyp_3036 : ((k : ℝ) * (lam / k)) ^ c₀ ≤ Y := by
    rw [core_arithmetic_eq_lem_17526]; exact (pow_le_pow_right₀ h_le_hyp_9244 (by omega)).trans h_eq_hyp_1020
  have h_le_hyp_12892 : S ^ c₀ ≤ (Y : ℝ) := h_le_hyp_11210.trans h_sum_eq_hyp_14
  obtain ⟨V, hR, h_step_hyp_26492⟩ := hc₀ w β ω S G hreg Y n CoreArithmeticNs3504 h_step_hyp_25912 h_le_hyp_6210 h_step_hyp_59736 h_le_hyp_12892
  have h_step_hyp_55878 := h_step_hyp_26492 (lam / k) k B B (h_le_hyp_11210.trans ht) (h_le_hyp_11210.trans h_mem_hyp_4330) h_le_hyp_3036 val_fld_2436 hBS (by omega)
  have h_lt_hyp_976 : (0 : ℝ) < lam / k := lt_of_lt_of_le (by positivity) ht
  have h_step_hyp_26646 : Measurable (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) := ConvexMeasureNs150.measurable_le_lem_20 _ _
  have h_coeff_hyp_50 : ∀ μ, coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 1 := fun μ =>
    ConvexMeasureNs150.convex_measure_le_lem_2578 (by rw [core_arithmetic_eq_lem_17526]; exact h_le_hyp_11608) μ
  have he1 : 1 / (2 * (B : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ B := by exact_mod_cast val_fld_2436
    linarith
  have hB1 : 1 ≤ B := by omega
  have h_le_hyp_10786 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => (h_mem_hyp_1558 P hP).trans (h_step_hyp_3496.trans h_le_hyp_10414)
  have hswap := convex_measure_prop_of_log_lem_38 w (G := G) hreg hR h_le_hyp_10786
  have h_eq_hyp_3552 := convex_measure_prop_of_log_lem_40 w (G := G) hreg hR h_le_hyp_10786
  have log_le_fld_16 : (N : ℝ) ≤ Real.sqrt S := h_le_hyp_12420
  have h_le_hyp_9868 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have val_fld_5996 : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have hz : ∀ r < N, ∀ i, B ≤ i → ∀ μ, card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ = 0 := by
    intro r _ i hi μ
    show (CoreArithmeticNs3406.card_exists_lem_2 _ _ r i).toNNReal = 0
    rw [CoreArithmeticNs3406.core_arithmetic_eq_zero_lem_116 (h_coeff_hyp_50 μ) hB1 r hi]
    simp
  have h_lt_hyp_1790 : ∀ r < N, ∀ i μ,
      (card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) ≤ S - 1 := by
    intro r hr i μ
    have h1 := ConvexMeasureNs150.convex_measure_le_lem_1836 h_coeff_hyp_50 he0 r i μ
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    linarith
  have hlip : ∀ r < N, ∀ i μ μ', 0 < μ → 0 < μ' →
      |(card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) -
        card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ'| ≤
        S * |Real.log μ - Real.log μ'| := by
    intro r hr i μ μ' hμ hμ'
    have h1 := ConvexMeasureNs150.log_abs_le_lem_104 (lam := (k : ℝ) * (lam / k)) h_lt_hyp_976 (by rw [core_arithmetic_eq_lem_17526]; exact h_step_hyp_20636) he0 r i hμ hμ'
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    have h3 : (r : ℝ) / 2 ≤ S := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have h_eq_hyp_1204 : ∀ r < N, w.ArtinGaloisNs2378 ω S n
      (fun _ => ![card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V := by
    intro r hr
    refine ⟨?_, ?_, fun P hP => ⟨?_, ?_, h_le_hyp_10786 P hP, ?_⟩⟩
    · exact fun α => hR.1 α
    · simp; linarith
    · intro α
      fin_cases α <;> exact ConvexMeasureNs150.convex_measure_prop_of_measurable_lem_64 h_step_hyp_26646 h_coeff_hyp_50 hB1 r (by omega)
    · intro α m μ
      fin_cases α <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [h_lt_hyp_1790 r hr m μ])
    · obtain ⟨E, hE, -⟩ := hR.2.2.2 P hP
      exact ⟨E, hE⟩
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_hyp_31108 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) := mul_nonneg core_arithmetic_exists_lem_828 h_log_le_hyp_1076
  obtain ⟨hc, h_step_hyp_13634⟩ : ∃ x : ℝ, x = S ^ 30 + 4 * w.artinGaloisDef_1328 * lam * (40 * Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) + 2) * (1 + Real.log (Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (Y : ℝ) ^ 2) := ⟨_, rfl⟩
  have hσ1 : 1 ≤ Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_log_height_hyp_40 : Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * CoreArithmeticNs3504 : ℕ) : ℝ) + 2) ≤ S := by
    rw [Real.sqrt_le_iff]
    have := mul_le_mul_of_nonneg_right h_le_hyp_1344 hS0.le
    exact ⟨hS0.le, by rw [sq]; linarith⟩
  have h_le_hyp_6058 : (100 : ℝ) ≤ w.artinGaloisDef_1328 := w.val_fld_6436.hundred
  have h_step_hyp_40126 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ hc := by
    rw [h_step_hyp_13634]
    have h_step_hyp_55100 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := one_le_pow₀ h_le_hyp_11368
    have : 0 ≤ Real.log (2 * (Y : ℝ) ^ 2) := Real.log_nonneg (by linarith)
    positivity
  have h_lt_hyp_2122 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_step_hyp_12894.2.1
  have h_le_hyp_3982 : S ^ 40 ≤ lam := (pow_le_pow_right₀ hS1 (by omega)).trans h_step_hyp_15894
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := by
    have : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [hreg.2.2]
  have h_step_hyp_10084 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * S ^ 5 := by
    rw [h_step_hyp_13634]
    exact CoreArithmeticNs1366.polynomial_rings_le_lem h_le_hyp_9868 h_le_hyp_1344 h_lt_hyp_2122 (by linarith) (by linarith [Real.log_le_sub_one_of_pos hS0])
      h_step_hyp_12894.2.2.1 (by linarith) h_le_hyp_11368 matrix_linear_eq_lem_13028 h_step_hyp_3496 h_le_hyp_8964 h_log_hyp_112 h_le_hyp_3982 core_arithmetic_exists_lem_828 w.val_fld_6436.convex_measure_le_lem_1108 (by linarith) h_mem_hyp_1054
  have hHL : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * CoreArithmeticNs428 ^ 5 := by
    rw [h_step_hyp_13634]
    exact CoreArithmeticNs1366.polynomial_rings_le_lem h_le_hyp_9868 h_le_hyp_1344 h_lt_hyp_2122 hL2 h_finrank_le_hyp_28 h_eq_hyp_4060 h_step_hyp_25244 h_le_hyp_11368 matrix_linear_eq_lem_13028 h_step_hyp_3496 h_le_hyp_8964 h_log_hyp_112 h_le_hyp_3982 core_arithmetic_exists_lem_828
      w.val_fld_6436.convex_measure_le_lem_1108 (by linarith) prop_fld_2202
  have h_step_hyp_51624 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ G := by
    refine h_step_hyp_10084.trans (le_trans ?_ h_eq_hyp_7112)
    have h_step_hyp_62912 : (N : ℝ) * z ≤ S := by
      have := mul_le_mul log_le_fld_16 h_step_hyp_3496 (by linarith) (Real.sqrt_nonneg _)
      linarith
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 10 ^ 7 * S ^ 6 ≤ lam ^ 2 := by
      have h1 : S ^ 80 ≤ lam ^ 2 := by
        calc S ^ 80 = (S ^ 40) ^ 2 := by ring
          _ ≤ lam ^ 2 := pow_le_pow_left₀ (by positivity) h_le_hyp_3982 2
      have h3 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
        calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
          _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_hyp_1344 4
      have h4 : S ^ 4 * S ^ 6 ≤ S ^ 80 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hS0 6).le
      have core_arithmetic_eq_lem_23628 := pow_pos hS0 6
      linarith
    calc 10 ^ 7 * (N : ℝ) * lam * z * S ^ 5 = 10 ^ 7 * ((N : ℝ) * z) * lam * S ^ 5 := by ring
      _ ≤ 10 ^ 7 * S * lam * S ^ 5 := by gcongr
      _ = (10 ^ 7 * S ^ 6) * lam := by ring
      _ ≤ lam ^ 2 * lam := by gcongr
      _ = lam ^ 3 := by ring
  have val_fld_2938 : (N : ℝ) * (hc + S ^ 30) ≤ G := by linarith [pow_pos hS0 30]
  have h_le_hyp_3434 : (k : ℝ) * (lam / k) ≤ G := by
    rw [core_arithmetic_eq_lem_17526]; linarith [le_self_pow₀ h_le_hyp_9244 (show 3 ≠ 0 by norm_num)]
  have h_le_hyp_10888 : Real.log (((Y ^ 2 : ℕ) : ℝ)) ≤ S := by
    push_cast
    rw [Real.log_pow]
    push_cast
    linarith [Real.sqrt_nonneg S]
  have h_le_hyp_7032 : S ^ 4 ≤ lam / k := (pow_le_pow_right₀ hS1 (by omega)).trans ht
  have h_le_hyp_10042 : ∀ r < N, ∀ B' e', 0 ≤ B' → B' ≤ G → e' ≤ 4 * r / S →
      w.ConvexMeasureNs1088 ω S n (fun _ => ![card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V B' e' →
      w.ConvexMeasureNs1088 ω S n (fun _ => ![convexMeasureDef_308 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ)))
          (card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r),
        convexMeasureDef_146 (1 / (2 * (B : ℝ))) (card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r)])
        V (B' + hc) (e' + 2 / S) := by
    intro r hr B' e' hB0 h_le_hyp_7698 matrix_linear_eq_zero_lem_1192 hH
    have h_le_hyp_8856 : e' ≤ 3 / 2 := by
      have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
      have : 4 * (r : ℝ) / S ≤ 3 / 2 := by rw [div_le_iff₀ hS0]; linarith
      linarith
    have hst := w.convex_measure_prop_of_measurable_log_lem_2 hreg h_step_hyp_55878 le_rfl h_le_hyp_7032 (by rw [core_arithmetic_eq_lem_17526]; exact h_step_hyp_20636) h_le_hyp_3434 hσ1 h_log_height_hyp_40 h_le_hyp_10888 h_step_hyp_26646 h_coeff_hyp_50 he0
      he1 (by omega) (ConvexMeasureNs150.convex_measure_prop_of_measurable_lem_64 h_step_hyp_26646 h_coeff_hyp_50 hB1 r le_rfl) (h_lt_hyp_1790 r hr)
      (fun i μ => ConvexMeasureNs150.convex_measure_le_lem_3252 _ he0 r i μ) (hlip r hr) (h_eq_hyp_1204 r hr) hB0 h_le_hyp_7698 h_le_hyp_8856 hH
    refine hst.mono (le_of_eq ?_) le_rfl
    rw [h_step_hyp_13634, core_arithmetic_eq_lem_17526]
    push_cast
    ring
  have h_eq_hyp_7244 := w.convex_measure_prop_of_measurable_lem_102 hreg h_step_hyp_26646 h_coeff_hyp_50 he0 he1 (by omega) hz val_fld_5996 infPlaceFinPlaceDiscrDef val_fld_2938 hswap h_eq_hyp_3552 h_le_hyp_10042
  have h_step_hyp_10934 : ConvexMeasureShapesNs ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) N) := by
    refine ⟨fun P _ => ⟨fun _ => ConvexMeasureNs150.convex_measure_prop_of_measurable_lem_64 h_step_hyp_26646 h_coeff_hyp_50 hB1 N (by omega), fun _ m μ => ?_⟩, by simp; linarith, h_le_hyp_10786⟩
    have h1 := ConvexMeasureNs150.convex_measure_le_lem_1836 h_coeff_hyp_50 he0 N m μ
    linarith
  have h_coeff_eq_hyp_48 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs74.submoduleSubmoduleDef hreg h_step_hyp_10934 (by simp; linarith) h_step_hyp_25426 h_eq_hyp_5914 (fun _ => h_step_hyp_62604)
    (by linarith) (by rw [div_le_one hS0]; linarith) h_eq_hyp_7244
  rw [ConvexMeasureNs150.convex_measure_eq_lem_7284 core_arithmetic_exists_lem_758 h_le_hyp_11608 he0 N]
  intro X hX
  refine (h_coeff_eq_hyp_48 X hX).mono ?_ ?_
  · have hLc : (10 : ℝ) ^ 7 ≤ CoreArithmeticNs428 ^ (c₀ + 40) := by
      calc (10 : ℝ) ^ 7 ≤ 2 ^ 24 := by norm_num
        _ ≤ 2 ^ (c₀ + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ CoreArithmeticNs428 ^ (c₀ + 40) := pow_le_pow_left₀ (by norm_num) hL2 _
    have deriv_coeff_nat_deg_le_lem_6 : CoreArithmeticNs428 ^ (c₀ + 45) = CoreArithmeticNs428 ^ 5 * CoreArithmeticNs428 ^ (c₀ + 40) := by rw [← pow_add]; ring_nf
    have hpos : 0 ≤ (N : ℝ) * lam * z * CoreArithmeticNs428 ^ 5 := by positivity
    calc (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * CoreArithmeticNs428 ^ 5 := hHL
      _ = (N * lam * z * CoreArithmeticNs428 ^ 5) * 10 ^ 7 := by ring
      _ ≤ (N * lam * z * CoreArithmeticNs428 ^ 5) * CoreArithmeticNs428 ^ (c₀ + 40) := mul_le_mul_of_nonneg_left hLc hpos
      _ = N * lam * z * CoreArithmeticNs428 ^ (c₀ + 45) := by rw [deriv_coeff_nat_deg_le_lem_6]; ring
  · rw [← add_div, div_le_div_iff_of_pos_right hS0]
    linarith

end AnalyticZeroFree.Field.Quantitative
