module

public import Proofs.ConvexMeasure.FilterExpEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1560IntegralLeMeasurable
public import Proofs.ConvexMeasure.FilterAbsLeLog
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.ConvexMeasure.ConvexMeasureNs112ConvexMeasure336
public import Proofs.ConvexMeasure.BelowConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureHelpersNsHelpersConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1560

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_le_lem_1940 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (h : Θ ^ 10000 ≤ T) : Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ 10000 := by positivity
  have e : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
    rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul (by linarith),
      show ((10000 : ℕ) : ℝ) * (1 / 2000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← e]
  exact Real.rpow_le_rpow h0 h (by norm_num)

theorem convex_measure_le_lem_1450 {Θ : ℝ} (hΘ : 4 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have mvpoly_poly_eq_lem_1986 : Θ + 1 ≤ 2 * Θ := by linarith
  have polynomial_rings_eq_lem_4406 : 1 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  calc Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
    _ = 4 * Θ ^ 4 := by ring
    _ ≤ Θ * Θ ^ 4 := by gcongr
    _ = Θ ^ 5 := by ring

theorem abs_le_lem_2362 (v : Node2) : (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by
  cases v with
  | none => simp [mvpolyPolyDef_574]
  | some a => simp [mvpolyPolyDef_574]; norm_num

theorem convex_measure_eq_lem_5332 (i : Fin 3) :
    injAbsDef_2 i = some (-1) ∨ injAbsDef_2 i = some (-2) ∨ injAbsDef_2 i = none := by
  fin_cases i <;> simp [injAbsDef_2]

theorem log_card_le_of_inj_abs_lem {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
    {IsMatrixLinearNePred4 Θ : ℝ} (h_abs_hyp_42 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (diff_on_diff_exists_lem_8 : Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2) (hΘ : 4 ≤ Θ)
    (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) :
    Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ (2 * Θ ^ 2) ^ 2 := by
  set PolynomialRingsNs1660 : ℝ := max IsMatrixLinearNePred4 1 with h_le_hyp_1140
  have h1 : (1 : ℝ) ≤ PolynomialRingsNs1660 := le_max_right _ _
  have hc := ArtinDedekindLSeries.ConvexMeasureHelpersNs.card_le_of_inj_abs_lem 𝓔 hinj (IsMatrixLinearNePred4 := PolynomialRingsNs1660) (fun x α => (h_abs_hyp_42 x α).trans (le_max_left _ _))
    (by linarith)
  have h_log_le_hyp_28 : Real.log PolynomialRingsNs1660 ≤ Θ ^ 2 := by
    rcases le_total IsMatrixLinearNePred4 1 with h | h
    · rw [h_le_hyp_1140, max_eq_right h, Real.log_one]; positivity
    · rw [h_le_hyp_1140, max_eq_left h]; exact diff_on_diff_exists_lem_8
  have h_log_le_hyp_540 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_log_le_hyp_354 : Real.log (2 * PolynomialRingsNs1660 + 1) ≤ 2 + Θ ^ 2 := by
    have a : Real.log (2 * PolynomialRingsNs1660 + 1) ≤ Real.log (3 * PolynomialRingsNs1660) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    linarith
  have hpos : 0 ≤ Real.log (2 * PolynomialRingsNs1660 + 1) := Real.log_nonneg (by linarith)
  have h_card_le_hyp_188 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_eq_hyp_6070 : Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ (2 * Θ ^ 2) ^ 2 := by
    have mvpoly_poly_eq_lem_1986 : Θ + 1 ≤ 2 * Θ := by linarith
    have polynomial_rings_eq_lem_4406 : 2 + Θ ^ 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (2 + Θ ^ 2) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by gcongr
      _ = (2 * Θ ^ 2) ^ 2 := by ring
  have hlc : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * PolynomialRingsNs1660 + 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (MatrixLinearNs2330 𝓔 N)) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have := Real.log_le_log (by exact_mod_cast h0) hc
      rw [Real.log_pow] at this
      push_cast at this
      exact this
  calc Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ (κ * (m + 1) : ℝ) * Real.log (2 * PolynomialRingsNs1660 + 1) := hlc
    _ ≤ Θ * (Θ + 1) * (2 + Θ ^ 2) := mul_le_mul h_card_le_hyp_188 h_log_le_hyp_354 hpos (by positivity)
    _ ≤ (2 * Θ ^ 2) ^ 2 := h_eq_hyp_6070

theorem convex_measure_prop_of_log_inj_lem_4 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ))
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) {IsMatrixLinearNePred4 Θ : ℝ} (h_abs_hyp_42 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4)
    (diff_on_diff_exists_lem_8 : Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2) (hΘ : 4 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (v : Node2)
    (X : towerBound → MatrixLinearNs2330 𝓔 N) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)).Y X) ≤ 2 * Θ ^ 3 := by
  refine (ArtinDedekindLSeries.ConvexMeasureHelpersNs.convex_measure_prop_lem_1314 v (convexMeasureDef_790 𝓔 N) X hX).trans ?_
  have hs : √(Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * Θ ^ 2 by positivity)]
    exact Real.sqrt_le_sqrt (log_card_le_of_inj_abs_lem 𝓔 hinj h_abs_hyp_42 diff_on_diff_exists_lem_8 hΘ hκ hm)
  calc (m : ℝ) * √(Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
        mul_le_mul hm hs (Real.sqrt_nonneg _) (by linarith)
    _ = 2 * Θ ^ 3 := by ring

theorem convex_measure_le_lem_4208 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 1 ≤ (ϖ : ℝ)) (R : ℕ) (θ : ℝ≥0)
    (z : Node2 → ConvexMeasureNs1988 w Γ) {F : ℝ} (hF : 0 ≤ F) (hz : ∀ v (X : towerBound → Γ), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((z v).Y X) ≤ F) :
    PolynomialRingsNs52.coreArithmeticDef_414 (PolynomialRingsNs52.card_prop_lem_8 θ (convexMeasureDef_876 ϖ R z)) ≤ 12 * F + 72 := by
  by_cases hX : ∃ X : towerBound → Γ, MatrixLinearNs1134 X
  · obtain ⟨X, h_det_hyp_82⟩ := hX
    rw [PolynomialRingsNs52.matrix_linear_exists_lem_1344 _ X h_det_hyp_82]
    have h_ne_zero_hyp_1776 : 0 < ϖ := by rw [← NNReal.coe_pos]; linarith
    have h1 := ArtinDedekindLSeries.ConvexMeasureHelpersNs.convex_measure_le_lem_4114 (w := w) θ h_det_hyp_82.1 ((convexMeasureDef_876 ϖ R z).fix X h_det_hyp_82)
    have h2 := ArtinDedekindLSeries.ConvexMeasureHelpersNs.convex_measure_le_lem_3208 h_ne_zero_hyp_1776 R z hz X h_det_hyp_82
    have h3 : 2 / (ϖ : ℝ) ≤ 2 := div_le_self (by norm_num) hϖ
    have h4 : 22 / (ϖ : ℝ) ≤ 22 := div_le_self (by norm_num) hϖ
    exact h1.trans (by linarith)
  · unfold PolynomialRingsNs52.coreArithmeticDef_414
    rw [dif_neg hX]
    linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1560

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_prop_of_log_inj_lem_10 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : CoreArithmeticNs3364, ConvexMeasureNs1330 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, IsMatrixLinearNePred4 * (g.β * sc.T) ^ c ≤ Q' i) →
    ∀ K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))),
      Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) (Q := Q') 1) (convexMeasureDef_418 (κ := κ) ϖ R' K) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C * ConvexMeasureNs1482.tendstoDef sc 5) ∧
        PolynomialRingsNs52.coreArithmeticDef_414 (convexMeasureDef_418 (κ := κ) ϖ R' K) ≤ Θ ^ C ∧ PolynomialRingsNs52.coreArithmeticDef_414 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) ≤ Θ ^ C := by
  obtain ⟨c0, h0⟩ := abs_le_of_log_lem_2
  obtain ⟨ch, hh⟩ := ArtinDedekindLSeries.Filter.ConvexMeasureNs112.convex_measure_le_lem_4384
  refine ⟨8, c0 + ch + 10000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 R hR1 h_le_hyp_668 R' h_le_hyp_4870 h_le_hyp_972 sc' h_exp_le_hyp_114 hω hT hG hn
    Q' _ h_eq_hyp_7536 h_log_le_hyp_894 h_step_hyp_41174 K
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.val_fld_5624
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have prop_fld_1586 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) hS.prop_fld_538
  have h_le_hyp_11298 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) hS.prop_fld_538
  have h_log_hyp_348 : (250 : ℝ) ≤ sc.T := by nlinarith
  have hβ : sc.T ^ (c0 + ch + 10000) ≤ g.β := hE.exp_eventually_lem_18.2.2.2.1
  have val_fld_6406 : sc.T ^ 2 ≤ sc.T ^ (c0 + ch + 10000) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_4038 : (2 / 5 : ℝ) * g.β ≤ ϖ := by
    rw [hS.val_fld_4342]
    have := le_mul_of_one_le_right g.val_fld_5168.le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.val_fld_6058.le))
    linarith
  have h_le_hyp_1090 : 100 * sc.T ≤ (ϖ : ℝ) := by
    have : 250 * sc.T ≤ sc.T ^ 2 := by rw [sq]; nlinarith
    linarith
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_lt_hyp_78 : 0 < ϖ := by rw [← NNReal.coe_pos]; exact h_ne_zero_hyp_1776
  have h_step_hyp_49914 : (1 : ℝ) ≤ ϖ := by linarith
  have h_sum_hyp_8 : ∀ k, ConvexMeasureNs1482.tendstoDef sc' k = ConvexMeasureNs1482.tendstoDef sc k := fun k => by unfold ConvexMeasureNs1482.tendstoDef; rw [hT]
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := hE.convex_measure_le_lem_1900
  have h_card_le_hyp_188 : (κ : ℝ) * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
    rw [hT]
    have a0 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
    have a2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
    calc (κ : ℝ) * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) ≤ κ * (m + 1) * (1 + Θ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) a0
      _ ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ Θ ^ 5 := ConvexMeasureNs1560.convex_measure_le_lem_1450 (by linarith)
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := ConvexMeasureNs1560.convex_measure_le_lem_1940 h_le_hyp_10286 prop_fld_1586
  have h_step_hyp_32426 : ConvexMeasureNs1216 ((g.β * sc'.T) ^ c0) Q' := by
    rw [hT]; exact h_eq_hyp_7536.mono (pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
  have h_log_le_hyp_998 : ∀ i, Real.log (Q' i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by rw [hT]; exact h_log_le_hyp_894 i
  have hb : |((1 : ℤ) : ℝ)| * IsMatrixLinearNePred4 * (g.β * sc'.T) ^ c0 ≤ Q' (Fin.last m) := by
    rw [hT, Int.cast_one, abs_one, one_mul]
    have hq := h_step_hyp_41174 (Fin.last m)
    rcases le_total 0 IsMatrixLinearNePred4 with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)) h) hq
    · nlinarith [pow_nonneg (show (0 : ℝ) ≤ g.β * sc.T by linarith) c0,
        (Nat.cast_nonneg (Q' (Fin.last m)) : (0 : ℝ) ≤ (Q' (Fin.last m) : ℝ))]
  have h_step_hyp_41426 : ∀ i : Fin 3, Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) (Q := Q') 1)
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) K (injAbsDef_2 i)))
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N))) (4 * ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro i
    have h := h0 w sc' g (h_exp_le_hyp_114.mono (by omega)) 𝓔 IsMatrixLinearNePred4 h_abs_hyp_42 h_card_le_hyp_188 Q' h_step_hyp_32426 h_log_le_hyp_998 1 hb sc'.n
      (IsExpEqPred g i₀ kl val_fld_1420) K (injAbsDef_2 i) (ConvexMeasureNs1560.convex_measure_eq_lem_5332 i)
    rw [h_sum_hyp_8] at h
    exact Le.core_arithmetic_le_lem_78 (PolynomialRingsNs52.convex_measure_eq_lem_1682 h _)
      (mul_le_mul_of_nonneg_right (ConvexMeasureNs1560.abs_le_lem_2362 _) (convex_measure_le_lem_1566 sc 5))
  have hξ : ∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) K (injAbsDef_2 i))) (R' / ϖ)
      (ConvexMeasureNs1482.tendstoDef sc 2) := by
    intro i
    have h := hh w sc' g (h_exp_le_hyp_114.mono (by omega)) Θ hΘ
      (by rw [hT]; exact le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) hS.prop_fld_538)
      κ m hS.prop_fld_1336 hm hκ ϖ R' (by rw [hT]; linarith) (by rw [hG]; exact h_le_hyp_4870) Q' _ K (injAbsDef_2 i)
    rwa [h_sum_hyp_8] at h
  have hy : ∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N)))
      (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 2) := by
    intro i
    have h := ArtinDedekindLSeries.Below.convex_measure_prop_of_log_inj_lem (w := w) (by omega) hS hinj h_abs_hyp_42 h_step_hyp_37910 hR1 h_ne_zero_hyp_1776 hT (injAbsDef_2 i)
    rwa [h_sum_hyp_8] at h
  have h_mem_hyp_2010 := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_582 ArtinDedekindLSeries.ConvexMeasureHelpersNs.abs_le_lem_798 (by norm_num) h_lt_hyp_78
    (ξ := fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) K (injAbsDef_2 i)))
    (y := fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N))) h_step_hyp_41426 hξ hy
  have hfin := PolynomialRingsNs52.convex_measure_prop_lem_1688 (PolynomialRingsNs52.convex_measure_eq_lem_1682 h_mem_hyp_2010 3) (5 * m)
  have hδ : ((3 : ℝ≥0) : ℝ) * (4 * ConvexMeasureNs1482.tendstoDef sc 5 + 20 * ConvexMeasureNs1482.tendstoDef sc 2 + 100 / (ϖ : ℝ)) ≤
      Θ ^ 8 * ConvexMeasureNs1482.tendstoDef sc 5 := by
    have e2 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 5 :=
      ((matrix_linear_le_lem_866 sc 2).trans (matrix_linear_le_lem_866 sc 3)).trans (matrix_linear_le_lem_866 sc 4)
    have e0 := convex_measure_le_lem_1566 sc 5
    have einv : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
      unfold ConvexMeasureNs1482.tendstoDef
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h_step_hyp_3714 : 100 / (ϖ : ℝ) ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ h_ne_zero_hyp_1776 val_fld_2864]; linarith
    have h_log_le_hyp_1190 : (75 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ h_le_hyp_10286 (by norm_num))
    push_cast
    nlinarith
  have h_step_hyp_40674 : Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) (Q := Q') 1) (convexMeasureDef_418 (κ := κ) ϖ R' K) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
      (Θ ^ 8 * ConvexMeasureNs1482.tendstoDef sc 5) := Le.core_arithmetic_le_lem_78 hfin hδ
  have h_le_hyp_3244 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_le_hyp_10286
  have h_le_hyp_2042 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_le_hyp_6736 : Θ ^ 8 = Θ ^ 3 * Θ ^ 5 := by ring
  have h_le_hyp_7858 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have hk := mul_le_mul_of_nonneg_right h_le_hyp_2042 (by positivity : (0 : ℝ) ≤ Θ ^ 5)
  have h_le_hyp_4676 : PolynomialRingsNs52.coreArithmeticDef_414 (convexMeasureDef_418 (κ := κ) ϖ R' K) ≤ Θ ^ 8 := by
    refine (ConvexMeasureNs1560.convex_measure_le_lem_4208 h_step_hyp_49914 R' (5 * m) (fun v => convexMeasureDef_134 (κ := κ) K v) (F := Θ ^ 5)
      (by positivity) (fun v X hX => ConvexMeasureNs1560.convex_measure_prop_lem_362 hS h_exp_le_hyp_114.polynomial_rings_exists_lem_300 hn K v X hX)).trans ?_
    rw [h_le_hyp_6736]; norm_num at hk; linarith
  have h_eq_hyp_2426 : PolynomialRingsNs52.coreArithmeticDef_414 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) ≤ Θ ^ 8 := by
    refine (ConvexMeasureNs1560.convex_measure_le_lem_4208 h_step_hyp_49914 R (5 * m) (fun v => convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))
      (F := 2 * Θ ^ 3) (by positivity)
      (fun v X hX => ConvexMeasureNs1560.convex_measure_prop_of_log_inj_lem_4 𝓔 hinj h_abs_hyp_42 h_step_hyp_37910 (by linarith) hκ hm v X hX)).trans ?_
    rw [h_le_hyp_6736]; norm_num at hk; linarith
  exact ⟨h_step_hyp_40674, h_le_hyp_4676, h_eq_hyp_2426⟩

end ArtinDedekindLSeries.Filter
