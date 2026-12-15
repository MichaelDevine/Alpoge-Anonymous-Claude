module

public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart15
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1256

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_log_zmod_lem_10 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (s : CoreArithmeticNs3364) {a : ℕ → ℝ → ℝ≥0} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q]
    (hG : s.T ^ 20 ≤ s.G) (he : s.e ≤ (s.T ^ 2)⁻¹) (diff_on_diff_exists_lem_8 : Real.log Q₀ ≤ s.T / 2)
    (J₀ : w.ConvexMeasureNs1206 s Q₀ a) (B₀ : towerBound → ZMod Q₀) (X : towerBound → ZMod q) (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X)) :
    w.ConvexMeasureNs14 (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨hB, hX, hi⟩ := convex_measure_iff_lem_102.1 hBX
  have hV : MatrixLinearNs1134 (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) :=
    (Indep.wittSubspaceDef_454 hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  set T := s.T with h_step_hyp_60652
  set G := s.G with h_step_hyp_17858
  have hT : 100 ≤ T := s.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_le_hyp_12366 : T ^ 20 = T ^ 17 * T ^ 3 := by ring
  have h_le_hyp_3396 : 100 ^ 17 ≤ T ^ 17 := pow_le_pow_left₀ (by norm_num) hT 17
  have h_step_hyp_47444 : T ≤ G := le_trans (le_self_pow₀ val_fld_5822 (by norm_num)) hG
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_le_hyp_3752 : 10 ^ 30 * T ^ 3 ≤ G := by
    have h1 : (10 : ℝ) ^ 30 ≤ 100 ^ 17 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right (h1.trans h_le_hyp_3396) (show (0 : ℝ) ≤ T ^ 3 by positivity)
    linarith only [h2, h_le_hyp_12366, hG]
  have h_le_hyp_7464 : (10 : ℝ) ^ 36 ≤ G := by
    have h1 : (100 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 30 by norm_num)
    have h3 : (10 : ℝ) ^ 30 * 100 ^ 3 = 10 ^ 36 := by norm_num
    linarith only [h2, h3, h_le_hyp_3752]
  obtain ⟨y₀, hy₀, h_step_hyp_18242⟩ := J₀.approx _ hV
  have h_le_hyp_3870 : H B₀ ≤ T ^ 2 := by
    rw [MatrixLinearNs1134.H hB, ZMod.card]
    have h := mul_le_mul_of_nonneg_right val_fld_5822 val_fld_2864.le
    have e : T ^ 2 = T * T := by ring
    linarith only [diff_on_diff_exists_lem_8, h, e, val_fld_2864]
  have prop_fld_1244 : (0 : ℝ) < 1 / (10 * T) := by positivity
  have hδ1 : 1 / (10 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨s₀, hs₀, h_step_hyp_56128, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hB.1 (σ := T) (δ := 1 / (10 * T)) val_fld_5822 prop_fld_1244 hδ1 h_le_hyp_3870
  have hxw : (10 : ℝ) ^ 6 ≤ (G ^ 8) ^ 140 := by
    have h1 : (1 : ℝ) ≤ G ^ 8 := one_le_pow₀ val_fld_2938
    calc (10 : ℝ) ^ 6 ≤ G := by linarith only [h_le_hyp_7464]
      _ ≤ G ^ 8 := le_self_pow₀ val_fld_2938 (by norm_num)
      _ ≤ (G ^ 8) ^ 140 := le_self_pow₀ h1 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := log_prime_sum_iff_lem_2 hxw
  have h_log_height_hyp_12 : Real.log (T / (1 / (10 * T))) ≤ 10 * T ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T / (1 / (10 * T)) by positivity)
    have e : T / (1 / (10 * T)) = 10 * T ^ 2 := by field_simp
    rw [e] at h ⊢
    linarith
  have h_log_le_hyp_614 : 0 ≤ Real.log (T / (1 / (10 * T))) := by
    apply Real.log_nonneg
    rw [show T / (1 / (10 * T)) = 10 * T ^ 2 by field_simp]
    nlinarith
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, R = 20 * T * (1 + Real.log (T / (1 / (10 * T)))) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 2000 * (T + 1) := ⟨_, rfl⟩
  rw [← hR₁, ← hB₁] at hs₀
  have h_le_hyp_10952 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have h_le_hyp_11886 : R₁ ≤ G := by
    have h1 : R₁ ≤ 20 * T * (1 + 10 * T ^ 2) := by
      rw [hR₁]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have val_fld_5644 : T ≤ T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
    have e : 20 * T * (1 + 10 * T ^ 2) = 20 * T + 200 * T ^ 3 := by ring
    have h2 : 20 * T * (1 + 10 * T ^ 2) ≤ 10 ^ 30 * T ^ 3 := by
      rw [e]; linarith only [val_fld_5644, pow_pos val_fld_2864 3]
    linarith only [h1, h2, h_le_hyp_3752]
  have h_step_hyp_50296 : B₁ ≤ G := by
    have val_fld_5644 : T ≤ T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
    have : 2000 * (T + 1) ≤ 10 ^ 30 * T ^ 3 := by linarith only [val_fld_5644, val_fld_5822]
    rw [hB₁]; linarith only [this, h_le_hyp_3752]
  have val_fld_4718 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_step_hyp_40434 : 10 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ G by linarith only [h_le_hyp_7464]) h_ne_zero_hyp_1506.le
    have e : G * G = G ^ 2 := by ring
    linarith only [h, e]
  have hS2 : (100 : ℝ) ≤ G ^ 2 := by linarith only [h_step_hyp_40434, h_le_hyp_7464]
  have h_le_hyp_2128 : 1 / G ^ 2 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h_step_hyp_40434, h_step_hyp_47444])
  have h_step_hyp_6306 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    refine le_trans ?_ hΛ
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ val_fld_2938 (by norm_num)
  obtain ⟨w₁, hw₁, h_step_hyp_27630, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS2 h_le_hyp_2128 hδ1 val_fld_4718 (h_le_hyp_11886.trans val_fld_4718) val_fld_4718
    (h_step_hyp_50296.trans val_fld_4718) h_step_hyp_6306 hy₀ hs₀
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, R = G + R₁ + 1 / (10 * T) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = G + B₁ + 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) := ⟨_, rfl⟩
  rw [← hR₂, ← hB₂] at hw₁
  have h_mem_hyp_3950 : 1 / (10 * T) ≤ 1 := hδ1
  have h_log_le_hyp_990 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506]
  have h_log_le_hyp_1070 : 0 ≤ Real.log G := Real.log_nonneg val_fld_2938
  have h_le_hyp_4974 : G ≤ R₂ := by rw [hR₂]; linarith
  have h_le_hyp_3208 : R₂ ≤ 3 * G := by rw [hR₂]; linarith
  have h_le_hyp_5270 : B₂ ≤ G ^ 3 := by
    have hl : Real.log (G ^ 2) ≤ 2 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
    have h1 : 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) ≤ 10 ^ 4 * (3 * G) * (2 * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hl h_ne_zero_hyp_608 (by positivity)
    have h2 : (10 : ℝ) ^ 36 * G ^ 2 ≤ G ^ 3 := by
      have : G ^ 3 = G * G ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h_le_hyp_7464 (by positivity)
    have h3 : 2 * G + 6 * 10 ^ 4 * G ^ 2 ≤ 10 ^ 36 * G ^ 2 := by
      linarith only [h_step_hyp_40434, pow_pos h_ne_zero_hyp_1506 2]
    have e : 10 ^ 4 * (3 * G) * (2 * G) = 6 * 10 ^ 4 * G ^ 2 := by ring
    rw [hB₂]; linarith only [h1, h2, h3, e, h_step_hyp_50296]
  have h_lt_hyp_518 : 0 < R₂ := by linarith
  have prop_fld_1538 : (0 : ℝ) < (40 * R₂ * T) ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(40 * R₂ * T) ^ 2⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_1950 : 0 < N := by rw [hN]; exact Nat.ceil_pos.2 prop_fld_1538
  have h_le_hyp_8418 : (40 * R₂ * T) ^ 2 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have h_le_hyp_13672 : (N : ℝ) ≤ 14401 * G ^ 4 := by
    have h1 : (N : ℝ) < (40 * R₂ * T) ^ 2 + 1 := by rw [hN]; exact Nat.ceil_lt_add_one prop_fld_1538.le
    have h_step_hyp_34306 : 40 * R₂ * T ≤ 40 * (3 * G) * G :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_3208 (by norm_num)) h_step_hyp_47444 val_fld_2864.le (by positivity)
    have h2b : 40 * (3 * G) * G = 120 * G ^ 2 := by ring
    have h3 : (40 * R₂ * T) ^ 2 ≤ (120 * G ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h_step_hyp_34306.trans h2b.le) 2
    have h_step_hyp_14808 : (120 * G ^ 2) ^ 2 = 14400 * G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ val_fld_2938
    linarith
  have val_fld_650 : G ^ 4 * G ^ 4 = G ^ 8 := by ring
  have h_le_hyp_7120 : (10 : ℝ) ^ 36 ≤ G ^ 4 := h_le_hyp_7464.trans (le_self_pow₀ val_fld_2938 (by norm_num))
  have h_le_hyp_2452 : G ≤ G ^ 8 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_le_hyp_11942 : G ^ 2 ≤ G ^ 8 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have val_fld_3424 : (100 : ℝ) ≤ G ^ 8 := by linarith only [h_le_hyp_2452, h_le_hyp_7464]
  have h_le_hyp_14608 : 1 / G ^ 8 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h_step_hyp_40434, h_le_hyp_11942, h_step_hyp_47444])
  have h_le_hyp_8970 : R₂ ≤ G ^ 8 := by linarith only [h_le_hyp_3208, h_step_hyp_40434, h_le_hyp_11942, h_ne_zero_hyp_1506]
  have h_le_hyp_8086 : B₂ ≤ G ^ 8 := by
    have : G ^ 3 ≤ G ^ 8 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    linarith
  have h_le_hyp_12420 : (N : ℝ) ≤ G ^ 8 := by
    have h := mul_le_mul_of_nonneg_right (show (14401 : ℝ) ≤ G ^ 4 by linarith only [h_le_hyp_7120])
      (show (0 : ℝ) ≤ G ^ 4 by positivity)
    linarith only [h, val_fld_650, h_le_hyp_13672]
  obtain ⟨w₂, hw₂, h_step_hyp_11824, -⟩ := log_sqrt_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω val_fld_3424 h_le_hyp_14608 hδ1 h_le_hyp_8970 h_le_hyp_8086 hX.1 hw₁ h_le_hyp_1950 h_le_hyp_12420
    (σ := 1) one_pos le_rfl hΛ
  refine ⟨w₂, hw₂.mono ?_ ?_, ?_⟩
  · have h1 : G ^ 2 ≤ G ^ 10 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    linarith only [h1, h_step_hyp_40434, val_fld_2938, h_le_hyp_3208, h_mem_hyp_3950]
  · have h_le_hyp_11854 : Real.log (G ^ 8) ≤ 8 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_log_le_hyp_962 : 0 ≤ Real.log (G ^ 8) := by rw [Real.log_pow]; positivity
    have hR1 : R₂ + 1 ≤ 4 * G := by linarith
    have mvpoly_poly_tot_deg_le_lem_206 : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1) * Real.log (G ^ 8) ≤
        4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G)     * (8 * G) := by
      have h0 : (0 : ℝ) ≤ 4 * 10 ^ 5 * (N : ℝ)     := by positivity
      have hA : 4 * 10 ^ 5 * (N : ℝ) ≤ 4 * 10 ^    5 * (14401 * G ^ 4) := by linarith
      have hB : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1)    ≤ 4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) :=
        mul_le_mul hA hR1 (by linarith) (by positivity)
      exact mul_le_mul hB h_le_hyp_11854 h_log_le_hyp_962 (by positivity)
    have val_fld_5570 : (4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) * (8 * G) : ℝ) = 184332800000 * G ^ 6 := by ring
    have h_step_hyp_48100 : 10 ^ 12 * G ^ 6 ≤ G ^ 10 := by
      have e : G ^ 10 = G ^ 4 * G ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans   (by norm_num) h_le_hyp_7120) (by positivity)
    have h_eq_hyp_8478 : G ^ 3 ≤ G ^ 6 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ G ^ 6 := one_le_pow₀ val_fld_2938
    linarith only [mvpoly_poly_tot_deg_le_lem_206, val_fld_5570, h_step_hyp_48100, h_eq_hyp_8478, h_le_hyp_5270, core_arithmetic_eq_lem_23628]
  ·
    have hsq : 40 * R₂ * T ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (show 0 ≤ 40 * R₂ * T by positivity)]
      exact Real.sqrt_le_sqrt h_le_hyp_8418
    have hq : 2 * R₂ / Real.sqrt N ≤ 1 / (20 * T) := by
      have hpos : 0 < 40 * R₂ * T := by positivity
      calc 2 * R₂ / Real.sqrt N ≤ 2 * R₂ / (40 * R₂ * T) :=
            div_le_div_of_nonneg_left (by positivity) hpos hsq
        _ = 1 / (20 * T) := by
            have : R₂ ≠ 0 := by positivity
            field_simp; ring
    have d2 : dist (absDef_484 X w₁) (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) ≤
        dist w₁ (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) := CoreArithmeticNs24.core_arithmetic_le_lem_4532 X _ _
    have d3 := dist_triangle w₁ (y₀ ⊞₂ s₀) (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)
    have core_arithmetic_le_lem_3474 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 y₀ s₀ (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)
    have combinatorics_graph_eq_lem_3330 := dist_triangle w₂ (absDef_484 X w₁) (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀))
    have matrix_linear_eq_zero_lem_1192 : s.e ≤ 1 / (100 * T) := by
      refine he.trans ?_
      rw [one_div]
      have h := mul_le_mul_of_nonneg_right hT val_fld_2864.le
      have e : T ^ 2 = T * T := by ring
      exact inv_anti₀ (by positivity) (by linarith only [h, e])
    have hsum : 1 / (10 * T) + 1 / (20 * T) + (1 / (10 * T) + (1 / (100 * T) + 1 / (10 * T))) ≤ 1 / T := by
      have key : ∀ k : ℝ, 0 < k → 1 / (k * T) = (1 / T) / k := fun k hk => by field_simp
      rw [key 10 (by norm_num), key 20 (by norm_num), key 100 (by norm_num)]
      have ht := one_div_pos.2 val_fld_2864
      linarith only [ht]
    linarith only [h_step_hyp_11824, hq, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, h_step_hyp_27630, h_step_hyp_18242, h_step_hyp_56128, matrix_linear_eq_zero_lem_1192, hsum]

end ArtinDedekindLSeries.ConvexMeasureNs1256
