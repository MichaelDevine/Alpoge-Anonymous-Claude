module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.FilterAbsLeLog
public import Proofs.ConvexMeasure.FilterConvexMeasure622
public import Proofs.ConvexMeasure.ConvexMeasureNs112ConvexMeasure336
public import Proofs.ConvexMeasure.BelowConvexMeasureLe
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs430

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_2186 {x IsMatrixLinearNePred4 q : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : IsMatrixLinearNePred4 * x ^ b ≤ q) : IsMatrixLinearNePred4 * x ^ a ≤ q := by
  rcases le_total 0 IsMatrixLinearNePred4 with hR | hR
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) hR) h
  · have := pow_nonneg (zero_le_one.trans hx) a
    nlinarith

theorem abs_le_lem_798 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem convex_measure_le_lem_1940 {Θ T : ℝ} {c : ℕ} (hΘ : 100 ≤ Θ) (hc : 10000 ≤ c) (hT : Θ ^ c ≤ T) :
    Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : (Θ ^ 5) ^ (2000 : ℕ) ≤ T := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) hT
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
  convert h2 using 2; norm_num

theorem convex_measure_le_lem_2902 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ h_le_hyp_10286 (show 1 ≤ 4 by norm_num)
  have h2 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h3 : Θ ^ 3 ≤ Θ ^ 4 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have h4 : 4 * Θ ^ 4 ≤ Θ ^ 5 := by
    have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
    rw [e]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 4]
  have e : Θ * (Θ + 1) * (1 + Θ ^ 2) = Θ ^ 4 + Θ ^ 3 + Θ ^ 2 + Θ := by ring
  rw [e]; linarith

theorem abs_le_lem_2362 (v : Node2) : (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [mvpolyPolyDef_574]

theorem convex_measure_le_lem_4086 (sc : CoreArithmeticNs3364) (hT : (2 : ℝ) ^ 243 ≤ sc.T) :
    20 * ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 5 ∧ 100 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T ^ ((1 : ℝ) / 243) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_16180 : x ^ 243 = sc.T := by
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 243, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have hx2 : 2 ≤ x := by
    rcases lt_or_ge x 2 with hlt | h2
    · have h := pow_lt_pow_left₀ hlt hx0 (by norm_num : (243 : ℕ) ≠ 0)
      rw [h_step_hyp_16180] at h; linarith
    · exact h2
  have h_ne_zero_hyp_2016 : 0 < x := by linarith
  have matrix_linear_eq_lem_8308 : ConvexMeasureNs1482.tendstoDef sc 5 = x⁻¹ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [hx, ← Real.rpow_neg_one, ← Real.rpow_mul val_fld_2864.le]; congr 1; norm_num
  have e2 : ConvexMeasureNs1482.tendstoDef sc 2 = (x ^ 27)⁻¹ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 27, ← Real.rpow_mul val_fld_2864.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul val_fld_2864.le]; congr 1; norm_num
  constructor
  · rw [matrix_linear_eq_lem_8308, e2, ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) h_ne_zero_hyp_2016]
    have h_step_hyp_31432 : (2 : ℝ) ^ 26 ≤ x ^ 26 := pow_le_pow_left₀ (by norm_num) hx2 26
    have e : x ^ 27 = x * x ^ 26 := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_31432 hx0]
  · rw [matrix_linear_eq_lem_8308, ← h_step_hyp_16180, div_le_iff₀ (by positivity)]
    have e : x ^ 243 = x * x ^ 242 := by ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_2016.ne', one_mul]
    have h_le_hyp_12452 : (2 : ℝ) ^ 242 ≤ x ^ 242 := pow_le_pow_left₀ (by norm_num) hx2 242
    have h_le_hyp_11280 : (100 : ℝ) ≤ 2 ^ 242 := by norm_num
    linarith

theorem convex_measure_exists_lem_244 {ϖ T G : ℝ} (hϖ : 1 ≤ ϖ) (hT : 1 ≤ T) (hG : 10 * ϖ * T ≤ G) :
    ∃ R' : ℕ, ϖ * G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ G ^ 4 := by
  refine ⟨⌈ϖ * G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have h_ne_zero_hyp_1776 : (0 : ℝ) ≤ 10 * ϖ := by linarith
  have h_le_hyp_13034 : 10 * ϖ ≤ G := by
    have := mul_le_mul_of_nonneg_left hT h_ne_zero_hyp_1776
    linarith
  have h_ne_zero_hyp_1506 : (10 : ℝ) ≤ G := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ϖ * G ^ 2 by positivity)
  have a1 : 10 * (ϖ * G ^ 2) ≤ G ^ 3 :=
    calc 10 * (ϖ * G ^ 2) = (10 * ϖ) * G ^ 2 := by ring
      _ ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_13034 (sq_nonneg G)
      _ = G ^ 3 := by ring
  have a2 : (1000 : ℝ) ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h_ne_zero_hyp_1506 3
    norm_num at this
    linarith
  have a3 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs430

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter.ConvexMeasureNs430

set_option maxHeartbeats 800000 in
theorem convex_measure_le_of_log_inj_lem_4 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : CoreArithmeticNs3364) (g' : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, ConvexMeasureNs1216 ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, IsMatrixLinearNePred4 * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
    ∀ J : ∀ i, w.ConvexMeasureNs1206 sc' (2 ^ k i) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
      Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) (20 * ConvexMeasureNs1482.tendstoDef sc' 5) := by
  obtain ⟨ch, hh⟩ := abs_le_of_log_lem_2
  obtain ⟨cs, hs⟩ := ConvexMeasureNs112.convex_measure_le_lem_4384
  obtain ⟨_, cn, hn⟩ := convex_measure_prop_of_measurable_log_lem_6 hH
  refine ⟨8, ch + cs + cn + 10300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 h_step_hyp_45532 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 R hR1 _ sc' g' h_exp_le_hyp_114 _ h_step_hyp_26376 _ hβ' _ _ k hF h_eq_hyp_8212
    h_le_hyp_14672 _ J
  generalize hc : ch + cs + cn + 10300 = c at *
  have hΘ : (100 : ℝ) ≤ Θ := h_step_hyp_45532.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have prop_fld_1586 : Θ ^ c ≤ sc.T := h_step_hyp_45532.prop_fld_538
  have h_le_hyp_8128 : Θ ^ c ≤ sc'.T := by rw [h_step_hyp_26376]; exact prop_fld_1586
  have h_step_hyp_55652 : sc.T ^ c ≤ g.β := hE.exp_eventually_lem_18.2.2.2.1
  have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058.le; positivity)
  have h_le_hyp_4038 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [h_step_hyp_45532.val_fld_4342]
    have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 (by linarith [g.val_fld_5168] : (0 : ℝ) ≤ 2 / 5 * g.β)
    linarith
  have val_fld_6406 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_ne_zero_hyp_1776 : 0 < (ϖ : ℝ) := by linarith [g.val_fld_5168]
  have h_lt_hyp_1572 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_ne_zero_hyp_1776
  have h_le_hyp_6734 : sc.T ≤ ϖ := by
    have h_le_hyp_11280 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.artin_galois_le_lem_1846]
    linarith
  have h_le_hyp_8946 : sc'.T ≤ ϖ := by rw [h_step_hyp_26376]; exact h_le_hyp_6734
  have h_step_hyp_49958 : (1 : ℝ) ≤ sc'.T := by rw [h_step_hyp_26376]; exact val_fld_5822
  have hm1 : 1 ≤ m := h_step_hyp_45532.prop_fld_1336
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_hyp_45532.prop_fld_800) h_step_hyp_45532.r_le
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := h_step_hyp_45532.val_fld_5624
  have h_step_hyp_49914 : (1 : ℝ) ≤ ϖ := le_trans val_fld_5822 h_le_hyp_6734
  have h_le_hyp_11338 : 1 ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul h_step_hyp_49914 h_step_hyp_49958 zero_le_one (by linarith)
    linarith
  have h_le_hyp_9948 : (ϖ : ℝ) ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul_of_nonneg_left h_step_hyp_49958 h_ne_zero_hyp_1776.le
    linarith
  have h_log_le_hyp_894 : ∀ i, Real.log (((2 ^ k i : ℕ)) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i; rw [h_step_hyp_26376]; push_cast; exact h_eq_hyp_8212 i
  have hQR : ∀ i, IsMatrixLinearNePred4 * (g'.β * sc'.T) ^ c ≤ (((2 ^ k i : ℕ)) : ℝ) := by
    intro i; push_cast; exact h_le_hyp_14672 i
  have h_step_hyp_41426 : ∀ i : Fin 3, Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) (1 : ℤ))
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) J (injAbsDef_2 i)))
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N))) (4 * ConvexMeasureNs1482.tendstoDef sc' 5) := by
    intro i
    have coreArithmeticDef_2740 : injAbsDef_2 i = some (-1) ∨ injAbsDef_2 i = some (-2) ∨ injAbsDef_2 i = none := by
      fin_cases i <;> simp [injAbsDef_2]
    have diff_on_diff_exists_lem_8 : (κ : ℝ) * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
      have h5 := convex_measure_le_lem_1940 (c := c) hΘ (by omega) h_le_hyp_8128
      have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
      have hA : (κ : ℝ) * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) ≤ (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_758
      have hB : (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h_le_hyp_4042 (by linarith) (by positivity) (by linarith)
      linarith [convex_measure_le_lem_2902 hΘ]
    have hb : |((1 : ℤ) : ℝ)| * IsMatrixLinearNePred4 * (g'.β * sc'.T) ^ ch ≤ (((2 ^ k (Fin.last m) : ℕ)) : ℝ) := by
      rw [Int.cast_one, abs_one, one_mul]
      exact convex_measure_le_lem_2186 h_le_hyp_11338 (Nat.cast_nonneg _) (by omega) (hQR _)
    have h := hh w sc' g' (h_exp_le_hyp_114.mono (by omega)) 𝓔 IsMatrixLinearNePred4 h_abs_hyp_42 diff_on_diff_exists_lem_8 (fun i => 2 ^ k i)
      (hF.mono (pow_le_pow_right₀ h_le_hyp_11338 (by omega))) h_log_le_hyp_894 1 hb sc'.n
      (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))) J (injAbsDef_2 i) coreArithmeticDef_2740
    exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 h (mvpolyPolyDef_574 (injAbsDef_2 i)))
      (mul_le_mul_of_nonneg_right (abs_le_lem_2362 _) (convex_measure_le_lem_1566 sc' 5))
  have val_fld_2938 : g'.β * sc'.T ≤ sc'.G := le_trans (le_self_pow₀ h_le_hyp_11338 (by omega)) h_exp_le_hyp_114.matrix_linear_mem_of_mvpoly_poly_lem_134
  rw [hβ'] at val_fld_2938
  obtain ⟨R', h_le_hyp_4870, h_le_hyp_972⟩ := convex_measure_exists_lem_244 h_step_hyp_49914 h_step_hyp_49958 val_fld_2938
  have h_step_hyp_28618 : ∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) J (injAbsDef_2 i)))
      (R' / ϖ) (ConvexMeasureNs1482.tendstoDef sc' 2) := fun i =>
    hs w sc' g' (h_exp_le_hyp_114.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) h_le_hyp_8128) κ m hm1 h_le_hyp_6188 h_le_hyp_4042
      ϖ R' h_le_hyp_8946 h_le_hyp_4870 (fun i => 2 ^ k i) _ J (injAbsDef_2 i)
  have hyR : ∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N)))
      (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc' 2) := fun i =>
    Below.convex_measure_prop_of_log_inj_lem (c := c) (by omega) h_step_hyp_45532 hinj h_abs_hyp_42 h_step_hyp_37910 hR1 h_ne_zero_hyp_1776 h_step_hyp_26376 (injAbsDef_2 i)
  have h_mem_hyp_2010 := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_582 abs_le_lem_798 (by norm_num) h_lt_hyp_1572 h_step_hyp_41426 h_step_hyp_28618 hyR
  have h3 := PolynomialRingsNs52.convex_measure_eq_lem_1682 h_mem_hyp_2010 3
  have h_step_hyp_47996 := hn w sc' g' (h_exp_le_hyp_114.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) h_le_hyp_8128)
    κ m hm1 h_le_hyp_6188 h_le_hyp_4042 ϖ R' h_le_hyp_8946 h_le_hyp_9948 h_le_hyp_4870 h_le_hyp_972 (fun i => 2 ^ k i)
    (hF.mono (pow_le_pow_right₀ h_le_hyp_11338 (by omega))) h_log_le_hyp_894 (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η)))
    measurableSet_Ioc (by rw [hβ']; exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) J
  have h_eq_hyp_6176 : ((5 * m : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) := by push_cast; ring
  rw [h_eq_hyp_6176] at h_step_hyp_47996
  have hfin := PolynomialRingsNs52.convex_measure_prop_lem_472 h3 h_step_hyp_47996
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hfin ?_
  have h_le_hyp_8240 : (2 : ℝ) ^ 243 ≤ sc'.T :=
    calc (2 : ℝ) ^ 243 ≤ Θ ^ 243 := pow_le_pow_left₀ (by norm_num) (by linarith) 243
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
      _ ≤ sc'.T := h_le_hyp_8128
  obtain ⟨a, b⟩ := convex_measure_le_lem_4086 sc' h_le_hyp_8240
  have h_eq_hyp_5262 := matrix_linear_le_lem_866 sc' 4
  have h_le_hyp_11280 : 100 / (ϖ : ℝ) ≤ 100 / sc'.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) h_le_hyp_8946
  push_cast
  linarith

end ArtinDedekindLSeries.Filter
