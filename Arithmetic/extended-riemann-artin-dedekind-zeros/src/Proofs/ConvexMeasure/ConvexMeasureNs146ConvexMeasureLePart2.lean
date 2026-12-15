module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_le_lem_1566 (sc : CoreArithmeticNs3364) (k : ℕ) : 0 ≤ ConvexMeasureNs1482.tendstoDef sc k := by
  unfold ConvexMeasureNs1482.tendstoDef
  exact Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _

theorem convex_measure_le_lem_4190 (sc : CoreArithmeticNs3364) : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  unfold ConvexMeasureNs1482.tendstoDef
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)

theorem convex_measure_le_lem_3690 (sc : CoreArithmeticNs3364) : sc.T ^ (1 / 2000 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  unfold ConvexMeasureNs1482.tendstoDef
  rw [← Real.rpow_add val_fld_2864, ← Real.rpow_mul_natCast val_fld_2864.le]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem convex_measure_le_lem_1804 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {τ hh : ℝ} (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-2 : ℝ))
    (infPlaceFinPlaceDiscrDef : 0 ≤ hh) (h_mem_hyp_2814 : hh ≤ sc.T) : artinGaloisDef_72 τ hh ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1
  have h_le_hyp_5502 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
      _ = sc.T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul val_fld_2864.le]; norm_num
  have h2 : τ * hh ≤ sc.T ^ (-2 : ℝ) * sc.T := mul_le_mul hτ h_mem_hyp_2814 infPlaceFinPlaceDiscrDef (by positivity)
  have h3 : sc.T ^ (-2 : ℝ) * sc.T = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one val_fld_2864.ne']; norm_num
  have h4 : sc.T ^ (-(3 : ℝ) / 2) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_norm_lt_hyp_22 : (4 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h_le_hyp_5502 (by norm_num)
    have e : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5 : 4 * sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(1 : ℝ) / 2) := by
    have e : sc.T ^ (-(1 : ℝ) / 2) = sc.T ^ (1 / 2 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (by positivity)
  have core_arithmetic_eq_lem_23628 : sc.T ^ (-(1 : ℝ) / 2) ≤ ConvexMeasureNs1482.tendstoDef sc 5 ^ 2 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_mul_natCast val_fld_2864.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h7 : 3 * τ ^ ((3 : ℝ) / 4) + τ * hh ≤ ConvexMeasureNs1482.tendstoDef sc 5 ^ 2 := by linarith
  unfold artinGaloisDef_72
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * hh) ≤ Real.sqrt (ConvexMeasureNs1482.tendstoDef sc 5 ^ 2) := Real.sqrt_le_sqrt h7
    _ = ConvexMeasureNs1482.tendstoDef sc 5 := Real.sqrt_sq (convex_measure_le_lem_1566 sc 5)

theorem convex_measure_le_lem_2132 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 2000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 2000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have h2 : Θ ^ (2000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660]; norm_num
      _ ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

theorem val_le_lem_112 {c : ℕ} (hc : 2000 ≤ c) {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} (hN : CombinatoricsGraphNs h η β r k₀)
    (hR : ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0) :
    (convexMeasureDef_276 β r : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one val_fld_5822
  have hr : (2 * r : ℝ) ≤ convexMeasureDef_68 β r := by
    have hβ := hN.val_fld_5168
    have hβ' := hN.prop_fld_1198
    have h_le_hyp_4054 : 60 * (r : ℝ) / β ≤ convexMeasureDef_68 β r := Nat.le_ceil _
    have : 2 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hβ]; have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; nlinarith
    linarith
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have hΘ : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := convex_measure_le_lem_2132 val_fld_5822 hc hR.env.prop_fld_1010
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have e : ((10 : ℝ) ^ 5000) ^ (1 / 2000 : ℝ) = (10 : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h_step_hyp_48100 : (2 : ℝ) ≤ (10 : ℝ) ^ (5 / 2 : ℝ) :=
      le_trans (by norm_num) (Real.self_le_rpow_of_one_le (by norm_num) (by norm_num))
    linarith
  clear hT
  have e : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have h_eq_hyp_702 := hR.val_fld_5334
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
  rw [hρ, e]
  nlinarith

theorem combinatorics_graph_le_lem_3158 {x CoreArithmeticNs2008 T M : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : x ^ 2 ≤ CoreArithmeticNs2008 * T ^ (1 / 1000 : ℝ) * M) :
    x ≤ Real.sqrt |CoreArithmeticNs2008| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
  have e : Real.sqrt (T ^ (1 / 1000 : ℝ)) = T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT]; norm_num
  have h' : x ^ 2 ≤ |CoreArithmeticNs2008| * T ^ (1 / 1000 : ℝ) * M :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hM)
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (|CoreArithmeticNs2008| * T ^ (1 / 1000 : ℝ) * M) := Real.sqrt_le_sqrt h'
    _ = Real.sqrt |CoreArithmeticNs2008| * T ^ (1 / 2000 : ℝ) * Real.sqrt M := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _), e]

theorem abelian_heights_le_of_log_lem_6 {A P S h_step_hyp_58836 δ ε t matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 M CoreArithmeticNs2008 IsTendstoNeZeroPred2 MatrixLinearNs826 : ℝ}
    (hcone : A ^ 2 - A * δ - P * ε ≤ h_step_hyp_58836) (hS : S ^ 2 ≤ A ^ 2 + MatrixLinearNs826 * core_arithmetic_eq_lem_18972 ^ 2 * M)
    (h_ne_zero_hyp_1368 : 0 ≤ A) (hA : A ≤ Real.sqrt |CoreArithmeticNs2008| * t * Real.sqrt M) (hP0 : 0 ≤ P)
    (hP : P ≤ 3 * (Real.sqrt |CoreArithmeticNs2008| * t * Real.sqrt M)) (prop_fld_1244 : 0 ≤ δ) (hδ : δ ≤ 2 * matrix_linear_eq_lem_8308 * Real.sqrt M + 12 * matrix_linear_eq_lem_8308)
    (hε0 : 0 ≤ ε) (hε : ε ≤ |IsTendstoNeZeroPred2| * matrix_linear_eq_lem_8308 * Real.sqrt M) (matrix_linear_exists_lem_1318 : 0 ≤ t) (h_le_hyp_5278 : 0 ≤ matrix_linear_eq_lem_8308) (hte : t * matrix_linear_eq_lem_8308 ≤ core_arithmetic_eq_lem_18972 ^ 2)
    (prop_fld_1538 : 0 ≤ M) (hMs : Real.sqrt M ≤ M) :
    S ^ 2 - (|MatrixLinearNs826| + 14 * Real.sqrt |CoreArithmeticNs2008| + 3 * Real.sqrt |CoreArithmeticNs2008| * |IsTendstoNeZeroPred2|) * core_arithmetic_eq_lem_18972 ^ 2 * M ≤ h_step_hyp_58836 := by
  set q := Real.sqrt |CoreArithmeticNs2008| with hq
  set m := Real.sqrt M with hm
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hmm : m * m = M := Real.mul_self_sqrt prop_fld_1538
  have h_step_hyp_37186 : A * δ ≤ 14 * q * core_arithmetic_eq_lem_18972 ^ 2 * M := by
    have s1 : A * δ ≤ (q * t * m) * (2 * matrix_linear_eq_lem_8308 * m + 12 * matrix_linear_eq_lem_8308) :=
      mul_le_mul hA hδ prop_fld_1244 (by positivity)
    have s2 : (q * t * m) * (2 * matrix_linear_eq_lem_8308 * m + 12 * matrix_linear_eq_lem_8308) = q * (t * matrix_linear_eq_lem_8308) * (2 * (m * m) + 12 * m) := by ring
    have witt_subspace_eq_lem_2272 : 2 * (m * m) + 12 * m ≤ 14 * M := by rw [hmm]; linarith
    have witt_subspace_eq_lem_3180 : q * (t * matrix_linear_eq_lem_8308) * (2 * (m * m) + 12 * m) ≤ q * (t * matrix_linear_eq_lem_8308) * (14 * M) :=
      mul_le_mul_of_nonneg_left witt_subspace_eq_lem_2272 (by positivity)
    have witt_subspace_le_lem_560 : q * (t * matrix_linear_eq_lem_8308) * (14 * M) ≤ q * core_arithmetic_eq_lem_18972 ^ 2 * (14 * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte polynomial_rings_eq_lem_1442) (by positivity)
    nlinarith
  have hPε : P * ε ≤ 3 * q * |IsTendstoNeZeroPred2| * core_arithmetic_eq_lem_18972 ^ 2 * M := by
    have s1 : P * ε ≤ (3 * (q * t * m)) * (|IsTendstoNeZeroPred2| * matrix_linear_eq_lem_8308 * m) := mul_le_mul hP hε hε0 (by positivity)
    have s2 : (3 * (q * t * m)) * (|IsTendstoNeZeroPred2| * matrix_linear_eq_lem_8308 * m) = 3 * q * |IsTendstoNeZeroPred2| * (t * matrix_linear_eq_lem_8308) * (m * m) := by ring
    have witt_subspace_eq_lem_2272 : 3 * q * |IsTendstoNeZeroPred2| * (t * matrix_linear_eq_lem_8308) * (m * m) ≤ 3 * q * |IsTendstoNeZeroPred2| * core_arithmetic_eq_lem_18972 ^ 2 * (m * m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hte (by positivity)) (by positivity)
    rw [hmm] at s2 witt_subspace_eq_lem_2272
    linarith
  have h_det_le_hyp : MatrixLinearNs826 * core_arithmetic_eq_lem_18972 ^ 2 * M ≤ |MatrixLinearNs826| * core_arithmetic_eq_lem_18972 ^ 2 * M := by
    have : 0 ≤ core_arithmetic_eq_lem_18972 ^ 2 * M := by positivity
    nlinarith [le_abs_self MatrixLinearNs826]
  nlinarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146
