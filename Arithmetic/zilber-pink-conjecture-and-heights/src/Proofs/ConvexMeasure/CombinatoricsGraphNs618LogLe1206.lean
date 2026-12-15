module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart8
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLtPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1146

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem CoreArithmeticNs3364.log_le_lem_1206 (sc : CoreArithmeticNs3364) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [Finset.not_nonempty_iff_eq_empty.1 coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.prop_fld_2172 P hP) (sc.computable_exists_lem_38 P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.log_le_fld_60
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem convex_measure_prop_of_log_exp_lem_4 {C : ℕ} (hC : ∀ (w : CombinatoricsGraphNs232) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ)
    (ω : ConvexMeasureNs10) (q : ℕ) [NeZero q], (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi →
    hi < 1.09 * lam → ω.ConvexMeasureNs78 (lam ^ C) Y → ω.CoreArithmeticNs198 Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ →
    Y ^ n * lam ^ C ≤ q → (q : ℝ) ≤ Real.exp T →
    Nonempty (w.ArtinGaloisNs814 ω q n (core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (hW : ArtinGaloisNs1314 c sc g sc.T)
    (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q) (h_step_hyp_43328 : (q : ℝ) ≤ Real.exp sc.T)
    (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.ArtinGaloisNs814 sc.ω q sc.n (core_arithmetic_prop_of_matrix_lem (j + 1) (g.absDef_114 i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨hK, h_le_hyp_7728, hβ, hlo, hΛ, -, h_step_hyp_14172, -⟩ := hW
  obtain ⟨h7, h_eq_hyp_1020, h_le_hyp_8126⟩ := sc.log_le_lem_1206
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have hη := g.val_fld_6058
  have h_eq_zero_hyp_128 : C ≤ c := by nlinarith
  have det_ne_zero_fld : k * C ≤ c := by omega
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hβ
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with val_fld_4140
  have h_le_hyp_9244 : g.β ≤ lam := le_mul_of_one_le_right h_ne_zero_hyp_1696.le (Real.one_le_exp (by positivity))
  have h_le_hyp_6888 : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) h_le_hyp_7728) h_ne_zero_hyp_1696.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have val_fld_6406 : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by omega))
  have h_le_hyp_2182 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ val_fld_5822 det_ne_zero_fld) (le_trans hβ h_le_hyp_9244)
  have h_norm_ne_zero_hyp_4 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) h_le_hyp_6888 C) (pow_le_pow_right₀ h_mem_hyp_3552 h_eq_zero_hyp_128)
  have matrix_linear_eq_lem_5150 : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.prop_fld_1322])
    have h2 := g.prop_fld_1322
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [val_fld_4140, mul_assoc, ← Real.exp_add]; ring_nf
  have h_le_hyp_11608 : 0 < lam := by positivity
  have h_log_height_hyp_12 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
    nlinarith [sc.log_le_fld_60]
  have J := hC w (sc.T ^ k) val_fld_6406 sc.n (j + 1) lam lam (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans h_le_hyp_8126 (le_self_pow₀ val_fld_5822 (by omega))) j.2 h_le_hyp_2182 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right h_le_hyp_11608 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans h_norm_ne_zero_hyp_4 hlo) (sc.computable_exists_lem_38 P hP).1, (sc.computable_exists_lem_38 P hP).2⟩)
    (fun P hP => ⟨(h_step_hyp_14172 P hP).1, le_trans (h_step_hyp_14172 P hP).2 (by
      have h_mem_hyp_2608 : (0 : ℝ) ≤ ⌊sc.lo⌋₊ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ h_mem_hyp_2608
      have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
        rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 det_ne_zero_fld)
      linarith)⟩)
    (le_trans h_log_height_hyp_12 (le_self_pow₀ val_fld_5822 (by omega)))
    (le_trans h_norm_ne_zero_hyp_4 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left h_norm_ne_zero_hyp_4 (by positivity)) hq)
    (le_trans h_step_hyp_43328 (Real.exp_le_exp.2 (le_self_pow₀ val_fld_5822 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w J le_rfl (mul_le_mul_of_nonneg_right h_le_hyp_6888 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩


theorem log_le_lem_658 {T X R₀ β sumDef_210 K n : ℝ} (hT : 100 ≤ T) (hX : sumDef_210 * T ^ 3 = X) (h_mem_hyp_1064 : 1 ≤ sumDef_210) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + 2000 * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + sumDef_210⁻¹ / 10 ≤ 7 / 10 * sumDef_210⁻¹ ∧
    (K * n + 1) * X⁻¹ + sumDef_210⁻¹ / 10 ≤ sumDef_210⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have h_step_hyp_61424 : 0 < X := by rw [← hX]; positivity
  have h_step_hyp_38152 : X⁻¹ = sumDef_210⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * sumDef_210⁻¹ := by
    rw [h_step_hyp_38152]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (sumDef_210⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * sumDef_210⁻¹ := by ring
      _ ≤ 1 / 50 * sumDef_210⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have diff_on_diff_exists_lem_8 : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ β) (by linarith : (0:ℝ) ≤ T)) (by linarith : (0:ℝ) ≤ R₀)]
    have h2 : 2000 * N * S * Real.log (2 * S / X⁻¹) ≤ 2000 * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
    have h3 : 2000 * N * S * (2 * S * X) ≤ 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have h4 : 2 * β * T ^ 3 * R₀ + 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤
        β * T ^ 10 * R₀ ^ 2 * X := by
      have h_abs_le_hyp_42 : (288000 : ℝ) + 2 ≤ T ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
        norm_num at this ⊢; linarith
      have hX1 : 1 ≤ X := by nlinarith
      have h_le_hyp_668 : R₀ ≤ R₀ ^ 2 := by nlinarith
      have e1 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have a1 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
        have a2 : T ^ 3 * R₀ ≤ T ^ 6 * R₀ ^ 2 := mul_le_mul a1 h_le_hyp_668 (by positivity) (by positivity)
        have a3 : T ^ 6 * R₀ ^ 2 ≤ T ^ 6 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
        have polynomial_rings_le_lem_1128 : β * (T ^ 3 * R₀) ≤ β * (T ^ 6 * R₀ ^ 2 * X) :=
          mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
        nlinarith
      have e2 : 2000 * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) ≤ 288000 * (β * T ^ 6 * R₀ ^ 2 * X) := by
        have : T ^ 6 * R₀ ^ 2 * X ≤ β * T ^ 6 * R₀ ^ 2 * X := by
          have : 0 ≤ T ^ 6 * R₀ ^ 2 * X := by positivity
          nlinarith
        nlinarith
      have matrix_linear_eq_lem_9940 : (288000 + 2) * (β * T ^ 6 * R₀ ^ 2 * X) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
        have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 4 * (β * T ^ 6 * R₀ ^ 2 * X) := by ring
        rw [this]; gcongr
      linarith
    linarith
  · have hk := hNX
    have hy : 0 < sumDef_210⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < sumDef_210⁻¹ := by positivity
    nlinarith

theorem convex_measure_le_lem_402 {T sumDef_210 : ℝ} (hT : 100 ≤ T) (h_mem_hyp_1064 : 1 ≤ sumDef_210) :
    4 * artinGaloisDef_72 (2 * (sumDef_210 ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * sumDef_210⁻¹ := by
  have hy0 : 0 < sumDef_210⁻¹ := by positivity
  have hy1 : sumDef_210⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_mem_hyp_1064
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_step_hyp_4510 : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := sumDef_210⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (sumDef_210 ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have h_norm_le_hyp_32 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h_lt_hyp_562 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with h_step_hyp_45322
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by
    have mvpoly_poly_eq_lem_1986 : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul h_norm_le_hyp_32 h_lt_hyp_562 (by positivity) (by positivity)
    have polynomial_rings_eq_lem_4406 : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [h_step_hyp_45322]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [h_step_hyp_45322]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [h_step_hyp_45322]; ring, h_step_hyp_4510, mul_one]
  have core_arithmetic_prop_lem_2620 : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul h_norm_le_hyp_32 hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold artinGaloisDef_72
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem convex_measure_le_lem_3846 {T X R₀ β sumDef_210 N S B : ℝ} (hT : 100 ≤ T) (hX : sumDef_210 * T ^ 3 = X) (h_mem_hyp_1064 : 1 ≤ sumDef_210) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (sumDef_210⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_le_hyp_3804 : sumDef_210 ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ val_fld_5822)
  have log_height_le_lem_26 : 8 * S * N ^ 3 * B / (sumDef_210⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * sumDef_210 ^ 3) := by
    have : sumDef_210 ≠ 0 := by positivity
    field_simp; ring
  rw [log_height_le_lem_26]
  have h1 : 8 * S * N ^ 3 * B * (1000 * sumDef_210 ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have h_step_hyp_61424 : 0 ≤ X := by rw [← hX]; positivity
    have h_step_hyp_14068 : 0 ≤ R₀ := by linarith
    have h_ne_zero_hyp_1696 : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have h_step_hyp_61424 : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

end AnalyticZeroFree
