module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs508ConvexMeasureNs326
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs1672

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

theorem log_abs_le_lem_158 {T β z : ℝ} (hT : 100 ≤ T) (hβ : T ^ 35 ≤ β) (hz : 0 < z) (h_eq_hyp_6356 : z ≤ T) :
    2 * 10 ^ 8 * (4 * T ^ 2) ^ 5 * Real.log ((β * T) ^ 2) ≤ β / z := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_le_hyp_4184 : T ≤ T ^ 35 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 35 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_step_hyp_55652 : T ≤ β := h_le_hyp_4184.trans hβ
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  set s := Real.sqrt β with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr h_ne_zero_hyp_1696
  have hss : s ^ 2 = β := Real.sq_sqrt h_ne_zero_hyp_1696.le
  have h_log_le_hyp_372 : Real.log β = 2 * Real.log s := by
    rw [← hss, Real.log_pow]; push_cast; ring
  have h_step_hyp_59286 : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have h_log_hyp_580 : Real.log (β * T) ≤ 2 * Real.log β := by
    have h1 : Real.log (β * T) ≤ Real.log (β * β) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h_step_hyp_55652 h_ne_zero_hyp_1696.le)
    rw [Real.log_mul h_ne_zero_hyp_1696.ne' h_ne_zero_hyp_1696.ne'] at h1
    linarith
  have diff_on_diff_exists_lem_8 : Real.log ((β * T) ^ 2) ≤ 8 * s := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h_le_hyp_10192 : (10 : ℝ) ^ 26 ≤ T ^ 13 := by
    calc (10 : ℝ) ^ 26 = 100 ^ 13 := by norm_num
      _ ≤ T ^ 13 := pow_le_pow_left₀ (by norm_num) hT 13
  have hK : 16384 * 10 ^ 8 * T ^ 11 ≤ s := by
    have h2 : (16384 * 10 ^ 8 * T ^ 11) ^ 2 ≤ β := by
      have e : (16384 * 10 ^ 8 * T ^ 11 : ℝ) ^ 2 = 16384 ^ 2 * 10 ^ 16 * T ^ 22 := by ring
      have e2 : T ^ 35 = T ^ 13 * T ^ 22 := by ring
      have h_le_hyp_5538 : 0 ≤ T ^ 22 := by positivity
      rw [e]
      nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3
  rw [le_div_iff₀ hz]
  have matrix_linear_eq_lem_662 : (4 * T ^ 2) ^ 5 = 1024 * T ^ 10 := by ring
  rw [matrix_linear_eq_lem_662]
  have h_ne_zero_hyp_2010 : 0 ≤ T ^ 10 := by positivity
  calc 2 * 10 ^ 8 * (1024 * T ^ 10) * Real.log ((β * T) ^ 2) * z
      ≤ 2 * 10 ^ 8 * (1024 * T ^ 10) * (8 * s) * T := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)) h_eq_hyp_6356 hz.le (by positivity)
    _ = (16384 * 10 ^ 8 * T ^ 11) * s := by ring
    _ ≤ s * s := mul_le_mul_of_nonneg_right hK hs0.le
    _ = β := by rw [← hss]; ring

theorem convex_measure_le_lem_1878 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ),
    CoreArithmeticNs2922 c sc g S z → ∀ (M : ℝ), 1 ≤ M → ∀ {Γ : Type} [Fintype Γ] (Z : towerBound → Γ), MatrixLinearNs1134 Z →
    ∀ (x : w.A.M.F) (R D o : ℝ), w.ConvexMeasureNs14 x R D o → R ≤ 4 * sc.T ^ 2 → D ≤ 2 * g.β * sc.T →
      w.ConvexMeasureNs14 (absDef_484 Z x) (R + 1 / (2 * sc.T)) (D + M * g.β / z) (o + 1 / sc.T) := by
  refine ⟨280, fun c hc w sc g S z hm M hM Γ _ Z IsConvexMeasureExistsPred82 x R D o hx hR hD => ?_⟩
  obtain ⟨⟨-, -⟩, -, -, h_step_hyp_55652, -, hΛ, -⟩ := hm.exp_eventually_lem_18
  have hT := sc.artin_galois_le_lem_1846
  have hz := hm.prop_fld_696
  have h_step_hyp_3496 := hm.core_arithmetic_le_lem_4808
  have hSc := hm.prop_fld_548
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_hyp_348 : (10 : ℝ) ^ 10 ≤ sc.T := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ S ^ c := pow_le_pow_left₀ (by norm_num) (by linarith) c
      _ ≤ sc.T := hSc
  have h_le_hyp_15060 : sc.T ^ 35 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_le_hyp_4852 : sc.T ^ 15 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_le_hyp_4852
  have h_mem_hyp_3552 : 2 ≤ g.β * sc.T := by nlinarith
  have hr : ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs508.ConvexMeasureNs326 ((g.β * sc.T) ^ 2) (4 * sc.T ^ 2) 1 := by
    refine ⟨by nlinarith, ?_, ?_, le_refl _, ⟨sc.ω, ?_⟩⟩
    · have h_step_hyp_27294 : 0 ≤ sc.T ^ 14 := by positivity
      have hb : 65536 * sc.T ^ 14 ≤ g.β   := by
        calc 65536 * sc.T ^ 14 ≤ sc.T     * sc.T ^ 14 := by
              apply mul_le_mul_of_nonneg_right _ h_step_hyp_27294; linarith
          _ = sc.T ^ 15 := by ring
          _ ≤ g.β := h_le_hyp_4852
      have e1 : (4 * sc.T ^ 2) ^ 8 = (65536 * sc.T ^ 14) * sc.T ^ 2 := by ring
      have e2 : (g.β * sc.T) ^ 2 = (g.β   * g.β) * sc.T ^ 2 := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right    _ (by positivity)
      nlinarith
    · rw [div_le_one (by positivity)]
      nlinarith
    · rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hΛ
  have hη : 1 / (8 * (4 * sc.T ^ 2)) ≤ 1 / (2 * sc.T) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_le_hyp_6070 : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hP := ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs508.log_prop_lem_46 hr hx hR (by nlinarith) IsConvexMeasureExistsPred82.1 hη h_le_hyp_6070
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hSc
  have h_eq_hyp_6716 := log_abs_le_lem_158 hT h_le_hyp_15060 (by linarith) (by linarith : z ≤ sc.T)
  have h_ne_zero_hyp_434 : g.β / z ≤ M * g.β / z := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith
  have matrix_linear_eq_lem_9940 : 2 * (1 / (2 * sc.T)) = 1 / sc.T := by
    field_simp
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ hP le_rfl (by linarith) (by linarith)

end ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs1672
