module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618SumLeLog

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem artin_galois_le_lem_3674 {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 3)
    (hK : 1 ≤ K * t ^ 4) (hΛ : t ^ 20 ≤ Λ) : H / (K * Λ) ≤ 1 / 10 := by
  have matrix_linear_exists_lem_1318 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK0 : 0 < K := by
    by_contra hk
    push_neg at hk
    have : K * t ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (pow_nonneg matrix_linear_exists_lem_1318.le 4)
    linarith
  have h_norm_lt_hyp_22 : t ^ 16 ≤ K * Λ := by
    calc t ^ 16 = 1 * t ^ 16 := by ring
      _ ≤ (K * t ^ 4) * t ^ 16 := mul_le_mul_of_nonneg_right hK (pow_nonneg matrix_linear_exists_lem_1318.le 16)
      _ = K * t ^ 20 := by ring
      _ ≤ K * Λ := mul_le_mul_of_nonneg_left hΛ hK0.le
  have h13 : (10 : ℝ) ^ 17 ≤ t ^ 13 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 13)
  have hc3 : c * t ^ 3 ≤ 10 ^ 16 * t ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg matrix_linear_exists_lem_1318.le 3)
  have h_le_hyp_94 : 0 < K * Λ := lt_of_lt_of_le (pow_pos matrix_linear_exists_lem_1318 16) h_norm_lt_hyp_22
  rw [div_le_iff₀ h_le_hyp_94]
  have : 10 ^ 16 * t ^ 3 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 3 * 10 = 10 ^ 17 * t ^ 3 := by ring
      _ ≤ t ^ 13 * t ^ 3 := mul_le_mul_of_nonneg_right h13 (pow_nonneg matrix_linear_exists_lem_1318.le 3)
      _ = t ^ 16 := by ring
  nlinarith

variable (w : CombinatoricsGraphNs232)

theorem CombinatoricsGraphNs232.core_arithmetic_le_of_prime_lem_20 (P : Nat.Primes) {x f y z : w.A.M.F} {a b c : ℝ} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.A.primeDef_126 P (y ⊞₂ z)) (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) ≤ c) :
    dist (w.A.primeDef_126 P (x ⊞₂ f)) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.A.primeDef_126 P (x ⊞₂ f)) (w.A.primeDef_126 P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.core_arithmetic_le_of_prime_lem_46 P _ _) (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 : dist (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P f) ≤ a + b :=
    le_trans (convex_measure_eq_lem_7224 _ _ _ _)
      (add_le_add (le_trans (w.core_arithmetic_le_of_prime_lem_46 P _ _) hy) (le_trans (w.core_arithmetic_le_of_prime_lem_46 P _ _) hz))
  calc dist (w.A.primeDef_126 P (x ⊞₂ f)) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P f)
      ≤ dist (w.A.primeDef_126 P (x ⊞₂ f)) (w.A.primeDef_126 P (y ⊞₂ z)) +
          dist (w.A.primeDef_126 P (y ⊞₂ z)) (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) +
          dist (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

theorem CombinatoricsGraphNs232.core_arithmetic_prop_lem_2284 (sc : CoreArithmeticNs3364) {x x' f : w.A.M.F} {IsAbsExistsPred146 ArtinGaloisNs1484 h_eq_hyp_66 : ℝ}
    (hx : w.ConvexMeasureNs14 x sc.G sc.G sc.e) (hx' : w.ConvexMeasureNs14 x' sc.G sc.G sc.e) (core_arithmetic_eq_zero_lem_46 : f.integrable_integral_eq_of_tendsto_lem = 0)
    (hf : w.ConvexMeasureNs14 f IsAbsExistsPred146 ArtinGaloisNs1484 sc.e) (h_eq_hyp_2756 : 1 ≤ IsAbsExistsPred146) (h_poly_hyp_88 : IsAbsExistsPred146 ≤ 10 * (sc.G / sc.e)) (h_le_hyp_3164 : 0 ≤ ArtinGaloisNs1484)
    (hBf : ArtinGaloisNs1484 ≤ 3000 * sc.G)
    (h : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P f) (w.A.primeDef_126 P x' ⊞₂ w.A.primeDef_126 P f) ≤ h_eq_hyp_66) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ h_eq_hyp_66 + 20 * sc.e := by
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_ideal_eq_hyp_18 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans h_ideal_eq_hyp_18 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT h_step_hyp_47444
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.prop_fld_1558
  obtain ⟨t, h_step_hyp_29808⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← h_step_hyp_29808] at hΛ
  have h_eq_hyp_5786 : IsAbsExistsPred146 ≤ 10 * t := by rw [h_step_hyp_29808]; exact h_poly_hyp_88
  have h_le_hyp_7066 : t * sc.e = sc.G := by rw [h_step_hyp_29808, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [h_step_hyp_29808, le_div_iff₀ he]; nlinarith
  have h_le_hyp_1668 : sc.G ≤ t := by rw [h_step_hyp_29808, le_div_iff₀ he]; nlinarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t * sc.e := by rw [h_le_hyp_7066]; linarith
  have matrix_linear_exists_lem_1318 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have h_ne_zero_hyp_1770 : t ≠ 0 := matrix_linear_exists_lem_1318.ne'
  have polynomial_rings_le_lem_24 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg matrix_linear_exists_lem_1318.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  obtain ⟨δ, h_step_hyp_17576⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_hyp_17576]; positivity
  have prop_fld_1244 : δ ≠ 0 := hδ.ne'
  have hδ1 : δ ≤ 1 := by rw [h_step_hyp_17576]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [h_step_hyp_17576]; linarith
  have h_eq_hyp_4278 : IsAbsExistsPred146 + 2 * δ ≤ 11 * t := by rw [h_step_hyp_17576]; linarith [h_eq_hyp_5786]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.card_le_lem_90 hx hf hδ hS1 h_eq_hyp_4278
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.card_le_lem_90 hx' hf hδ hS1 h_eq_hyp_4278
  obtain ⟨K₁, h_step_hyp_52682⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [h_step_hyp_52682]; exact div_pos (pow_pos hδ 2) (by linarith)
  have h_step_hyp_31238 : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [h_step_hyp_52682]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_step_hyp_17576]; nlinarith
  have hH₁ : sc.G + ArtinGaloisNs1484 + 2000 * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have : 2000 * (11 * t) * (2 * (11 * t) / δ) ≤ 2000 * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    linarith only [this, h_le_hyp_1668, polynomial_rings_le_lem_24, hBf, matrix_linear_exists_lem_1318]
  have h_le_hyp_2414 : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [h_step_hyp_52682, h_step_hyp_17576, ← h_le_hyp_7066]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have h_le_hyp_1966 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul h_le_hyp_1966 ht (by norm_num) (by positivity)]
  have hs₁ := artin_galois_le_lem_3674 ht (by norm_num) hH₁ h_le_hyp_2414 hΛ
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2 + (sc.G + ArtinGaloisNs1484 + 2000 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      (sc.G + ArtinGaloisNs1484 + 2000 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P =>
        dist (w.A.primeDef_126 P (x ⊞₂ f)) (w.A.primeDef_126 P (x' ⊞₂ f)) ≤ h_eq_hyp_66 + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω K₁ hK₁
    have m₂ := hm₂ sc.ω K₁ hK₁
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [h_step_hyp_31238] at hP₁ hP₂
    have d₁ := w.core_arithmetic_le_of_prime_lem_20 P hy₁ hz₁ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    have d₂ := w.core_arithmetic_le_of_prime_lem_20 P hy₂ hz₂ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    calc dist (w.A.primeDef_126 P (x ⊞₂ f)) (w.A.primeDef_126 P (x' ⊞₂ f))
        ≤ dist (w.A.primeDef_126 P (x ⊞₂ f)) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P f) +
            dist (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P f) (w.A.primeDef_126 P x' ⊞₂ w.A.primeDef_126 P f) +
            dist (w.A.primeDef_126 P x' ⊞₂ w.A.primeDef_126 P f) (w.A.primeDef_126 P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + h_eq_hyp_66 +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.A.primeDef_126 P x' ⊞₂ w.A.primeDef_126 P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = h_eq_hyp_66 + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, h_step_hyp_9510, hyx⟩ := id hx
  obtain ⟨yx', h_step_hyp_43272, hyx'⟩ := id hx'
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := log_le_lem_1408 w h_step_hyp_9510 core_arithmetic_eq_zero_lem_46 hf hδ hδ1 val_fld_2938 h_eq_hyp_2756 rfl rfl
  obtain ⟨u', hu', h_step_hyp_10352, -⟩ := log_le_lem_1408 w h_step_hyp_43272 core_arithmetic_eq_zero_lem_46 hf hδ hδ1 val_fld_2938 h_eq_hyp_2756 rfl rfl
  have hA : w.ConvexMeasureNs14 (x ⊞₂ f) (2 * (sc.G + IsAbsExistsPred146 + 4))
      (sc.G + ArtinGaloisNs1484 + 2000 * (sc.G + IsAbsExistsPred146 + 4) * Real.log (2 * (sc.G + IsAbsExistsPred146 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (convex_measure_eq_lem_7224 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.ConvexMeasureNs14 (x' ⊞₂ f) (2 * (sc.G + IsAbsExistsPred146 + 4))
      (sc.G + ArtinGaloisNs1484 + 2000 * (sc.G + IsAbsExistsPred146 + 4) * Real.log (2 * (sc.G + IsAbsExistsPred146 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add h_step_hyp_10352 (convex_measure_eq_lem_7224 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + IsAbsExistsPred146 + 4 ≤ 12 * t := by linarith [h_eq_hyp_5786]
  have h_le_hyp_6050 : 1 ≤ sc.G + IsAbsExistsPred146 + 4 := by linarith
  have h_ne_hyp_304 : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1284 matrix_linear_exists_lem_1318.le
  have hq₂ : 2 * (sc.G + IsAbsExistsPred146 + 4) / δ ≤ 2400 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_step_hyp_17576]; linarith only [h_ne_hyp_304, hS₂]
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (sc.G + IsAbsExistsPred146 + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, h_step_hyp_17576]; linarith)
  have diff_on_diff_exists_lem_8 : Real.log (2 * (sc.G + IsAbsExistsPred146 + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ)) (by linarith)
  have h_step_hyp_60686 : sc.G + ArtinGaloisNs1484 + 2000 * (sc.G + IsAbsExistsPred146 + 4) * Real.log (2 * (sc.G + IsAbsExistsPred146 + 4) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (sc.G + IsAbsExistsPred146 + 4) * Real.log (2 * (sc.G + IsAbsExistsPred146 + 4) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS₂ (by norm_num)) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by linarith)
    linarith only [h1, h_le_hyp_1668, polynomial_rings_le_lem_24, hBf, matrix_linear_exists_lem_1318]
  have h_mvpoly_poly_eq_hyp_42 : 2 * (sc.G + IsAbsExistsPred146 + 4) + 2 * δ ≤ 25 * t := by rw [h_step_hyp_17576]; linarith
  obtain ⟨K₃, h_step_hyp_35768⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [h_step_hyp_35768]; exact div_pos (pow_pos hδ 2) (by linarith)
  have h_step_hyp_21660 : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [h_step_hyp_35768]; field_simp
  have h_le_hyp_5302 : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_step_hyp_17576]; linarith only [h_ne_hyp_304]
  have h_le_hyp_5880 : (sc.G + ArtinGaloisNs1484 + 2000 * (sc.G + IsAbsExistsPred146 + 4) * Real.log (2 * (sc.G + IsAbsExistsPred146 + 4) / δ)) +
      (sc.G + ArtinGaloisNs1484 + 2000 * (sc.G + IsAbsExistsPred146 + 4) * Real.log (2 * (sc.G + IsAbsExistsPred146 + 4) / δ)) +
      2000 * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 9 * t ^ 3 := by
    have h1 : 2000 * (25 * t) * (2 * (25 * t) / δ) ≤ 2000 * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul_of_nonneg_left h_le_hyp_5302 (by linarith)
    linarith only [h1, h_step_hyp_60686, polynomial_rings_le_lem_24, matrix_linear_exists_lem_1318]
  have val_fld_4718 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have h_le_hyp_6758 : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [h_step_hyp_35768, h_step_hyp_17576, ← h_le_hyp_7066]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul val_fld_4718 ht (by norm_num) (by positivity)]
  have hs₃ := artin_galois_le_lem_3674 ht (by norm_num) h_le_hyp_5880 h_le_hyp_6758 hΛ
  have key := w.sqrt_le_of_card_lem hA hA' hδ h_mvpoly_poly_eq_hyp_42 h_mvpoly_poly_eq_hyp_42 hK₃ sc.ω h_step_hyp_56812 (by linarith)
  rw [h_step_hyp_21660, Real.sqrt_sq hδ.le] at key
  rw [h_step_hyp_17576] at key
  linarith

end AnalyticZeroFree
