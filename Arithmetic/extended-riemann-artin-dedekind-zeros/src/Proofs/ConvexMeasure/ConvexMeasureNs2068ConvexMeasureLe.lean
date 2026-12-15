module

public import Proofs.ConvexMeasure.FilterExpEq
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2068LogLe1630
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1496CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1496ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1496ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1496SumLePred88
public import Proofs.ConvexMeasure.FilterConvexMeasureLePart2
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs2068

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_le_lem_4084 {Y X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MetricSpace Y] [CoreArithmeticNs3666 Y]
    [CoreArithmeticNs176 Y] (ι : Y → X) (hι : ∀ u v, tensorLiouvilleDef_126 (ι u) (ι v) = tensorLiouvilleDef_126 u v) {a b : X} {x g : Y} {ϖ : ℝ≥0}
    (hϖ : 0 < (ϖ : ℝ)) {L δ M : ℝ} (hL : L * ϖ ≤ tensorLiouvilleDef_126 x g) (ha : dist a (ι (ϖ⁻¹ • x)) ≤ δ)
    (hb : dist b (ι g) ≤ δ) (hna : norm_integral_eq_of_measurable_lem a ≤ M) (hnb : norm_integral_eq_of_measurable_lem b ≤ M) :
    L - (δ * M + (M + δ) * δ) ≤ tensorLiouvilleDef_126 a b := by
  have core_arithmetic_le_lem_4728 := abs_le_lem_896 a b (ι g)
  have core_arithmetic_le_lem_2850 := abs_le_lem_896 (ι g) a (ι (ϖ⁻¹ • x))
  rw [convex_measure_eq_lem_500 (ι g) a, convex_measure_eq_lem_500 (ι g) (ι (ϖ⁻¹ • x)), hι, convex_measure_eq_lem_1146] at core_arithmetic_le_lem_2850
  have hng : norm_integral_eq_of_measurable_lem (ι g) ≤ M + δ := by
    have h1 : norm_integral_eq_of_measurable_lem (ι g) ≤ dist (ι g) b + norm_integral_eq_of_measurable_lem b := by
      show dist (ι g) 0 ≤ dist (ι g) b + dist b 0
      exact dist_triangle _ _ _
    rw [dist_comm] at h1
    linarith
  have h_ne_zero_hyp_1230 : 0 ≤ norm_integral_eq_of_measurable_lem a := dist_nonneg
  have h_eq_hyp_8300 : 0 ≤ norm_integral_eq_of_measurable_lem (ι g) := dist_nonneg
  have core_arithmetic_eq_lem_3242 : 0 ≤ dist b (ι g) := dist_nonneg
  have has_deriv_eq_lem_62 : 0 ≤ dist a (ι (ϖ⁻¹ • x)) := dist_nonneg
  have h_le_hyp_1986 : L ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 x g := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ hϖ]
    linarith [mul_comm L (ϖ : ℝ)]
  have e1 : norm_integral_eq_of_measurable_lem a * dist b (ι g) ≤ M * δ := mul_le_mul hna hb core_arithmetic_eq_lem_3242 (h_ne_zero_hyp_1230.trans hna)
  have e2 : norm_integral_eq_of_measurable_lem (ι g) * dist a (ι (ϖ⁻¹ • x)) ≤ (M + δ) * δ := mul_le_mul hng ha has_deriv_eq_lem_62 (h_eq_hyp_8300.trans hng)
  have a1 := (abs_le.mp core_arithmetic_le_lem_4728).1
  have a2 := (abs_le.mp core_arithmetic_le_lem_2850).1
  linarith

theorem log_le_lem_1450 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : CoreArithmeticNs3364, ConvexMeasureNs1330 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q' α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ B : towerBound → MatrixLinearNs796 (κ := κ) Q', MatrixLinearNs1134 B →
      sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
        5 * κ * (ArtinGaloisNs2082 m : ℝ) * (artinGaloisDef_1432 - ε / 2) - 1 / 2 ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B)) (w.A.primeDef_126 P ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B)) := by
  obtain ⟨IsMatrixLinearExistsPred476, matrix_deriv_coeff_eq_lem, ha⟩ := log_le_lem_1592 hH
  obtain ⟨val_lt_lem_128, hj⟩ := ConvexMeasureNs1496.combinatorics_graph_le_lem_2592
  obtain ⟨LinearRecurrenceNs138, cs, hs⟩ := ConvexMeasureNs1496.log_le_lem_52 hH
  obtain ⟨ce, he⟩ := convex_measure_le_lem_164 (IsMatrixLinearExistsPred476 + 1) (IsMatrixLinearExistsPred476 + 1)
  refine ⟨IsMatrixLinearExistsPred476 + LinearRecurrenceNs138, matrix_deriv_coeff_eq_lem + val_lt_lem_128 + cs + ce + 10, ?_⟩
  intro w sc g hE ε Θ r κ m N val_fld_4070 ϖ i₀ kl val_fld_1420 hS R' h_le_hyp_4870 h_le_hyp_972 sc' h_exp_le_hyp_114 hω hT hG hn Q' h_lt_hyp_2238 h_eq_hyp_7536 h_step_hyp_40828 K J' B hB
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_4846 : ∀ c', c' ≤ matrix_deriv_coeff_eq_lem + val_lt_lem_128 + cs + ce + 10 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_le_hyp_10286 h).trans hS.prop_fld_538
  have h_mem_hyp_3552 : sc.T ^ (matrix_deriv_coeff_eq_lem + val_lt_lem_128 + cs + ce + 10) ≤ g.β := hE.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_2086 : (100 : ℝ) ≤ g.β := le_trans h_le_hyp_13692 (le_trans (le_self_pow₀ val_fld_5822 (by omega)) h_mem_hyp_3552)
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hlo : (g.β * sc.T) ^ (matrix_deriv_coeff_eq_lem + val_lt_lem_128 + cs + ce + 10) ≤ sc.lo := hE.exp_eventually_lem_18.2.2.2.2.1
  have matrix_eq_lem_2288 : ConvexMeasureNs1216 ((g.β * sc.T) ^ matrix_deriv_coeff_eq_lem) Q' := h_eq_hyp_7536.mono (pow_le_pow_right₀ h_le_hyp_5008 (by omega))
  have matrix_eq_lem_1888 : ConvexMeasureNs1216 ((g.β * sc.T) ^ cs) Q' := h_eq_hyp_7536.mono (pow_le_pow_right₀ h_le_hyp_5008 (by omega))
  obtain ⟨-, -, hnx, hny⟩ := ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega))
    R' h_le_hyp_4870 h_le_hyp_972 sc' (h_exp_le_hyp_114.mono (by omega)) hω hT hG hn Q' matrix_eq_lem_2288 h_step_hyp_40828 K J' B hB
  have hmn : m ≤ sc.n := hS.prop_fld_800.trans hS.r_le_n
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.prop_fld_800).trans hS.r_le
  have hj' := hj w sc g (hE.mono (by omega)) Θ h_le_hyp_4388 (h_le_hyp_4846 val_lt_lem_128 (by omega)) κ m h_le_hyp_6188 hS.val_fld_5624 Q'
    (ConvexMeasureNs1496.IsSumLePred88 g m i₀ kl val_fld_1420) J' B hB
  have hs' := hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega))
    R' h_le_hyp_4870 h_le_hyp_972 sc' (h_exp_le_hyp_114.mono (by omega)) hω hT hG hn Q' matrix_eq_lem_1888 h_step_hyp_40828 K B hB
  have h_eq_hyp_740 := he sc Θ h_le_hyp_4388 (h_le_hyp_4846 ce (by omega))
  have h_le_hyp_56 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := matrix_linear_le_lem_866 sc 4
  have h_le_hyp_7824 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_le_hyp_3596 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ 1 := log_abs_le_lem_178 sc 4
  have h_eq_hyp_322 : ConvexMeasureNs1482.tendstoDef sc 4 * Θ ^ IsMatrixLinearExistsPred476 + (Θ ^ IsMatrixLinearExistsPred476 + ConvexMeasureNs1482.tendstoDef sc 4) * ConvexMeasureNs1482.tendstoDef sc 4 ≤ 1 / 2 := by
    have deriv_coeff_nat_deg_le_lem_6 : Θ ^ (IsMatrixLinearExistsPred476 + 1) = Θ ^ IsMatrixLinearExistsPred476 * Θ := pow_succ Θ IsMatrixLinearExistsPred476
    have val_fld_5594 : 0 ≤ Θ ^ IsMatrixLinearExistsPred476 := by positivity
    have val_fld_5610 : 1 ≤ Θ ^ IsMatrixLinearExistsPred476 := one_le_pow₀ h_le_hyp_10286
    have h5 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := h_le_hyp_7824.trans h_le_hyp_56
    have core_arithmetic_eq_lem_23628 : ConvexMeasureNs1482.tendstoDef sc 5 * (Θ ^ IsMatrixLinearExistsPred476 * Θ) ≤ 1 / 3 := by
      have h := h_eq_hyp_740
      rw [deriv_coeff_nat_deg_le_lem_6] at h
      have e : ConvexMeasureNs1482.tendstoDef sc 5 * (1 + Θ ^ IsMatrixLinearExistsPred476 * Θ + 2 * (Θ ^ IsMatrixLinearExistsPred476 * Θ)) =
          ConvexMeasureNs1482.tendstoDef sc 5 + 3 * (ConvexMeasureNs1482.tendstoDef sc 5 * (Θ ^ IsMatrixLinearExistsPred476 * Θ)) := by ring
      rw [e] at h
      linarith
    have h7 : ConvexMeasureNs1482.tendstoDef sc 5 * Θ ^ IsMatrixLinearExistsPred476 ≤ 1 / 300 := by
      have h1 : ConvexMeasureNs1482.tendstoDef sc 5 * Θ ^ IsMatrixLinearExistsPred476 * 100 ≤ ConvexMeasureNs1482.tendstoDef sc 5 * Θ ^ IsMatrixLinearExistsPred476 * Θ :=
        mul_le_mul_of_nonneg_left h_le_hyp_4388 (by positivity)
      have e2 : ConvexMeasureNs1482.tendstoDef sc 5 * (Θ ^ IsMatrixLinearExistsPred476 * Θ) = ConvexMeasureNs1482.tendstoDef sc 5 * Θ ^ IsMatrixLinearExistsPred476 * Θ := by ring
      linarith
    have h_dvd_hyp_98 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 / 300 := by
      have := le_mul_of_one_le_right h5 val_fld_5610
      linarith
    have h_eq_hyp_32 : ConvexMeasureNs1482.tendstoDef sc 4 * Θ ^ IsMatrixLinearExistsPred476 ≤ 1 / 300 := le_trans (mul_le_mul_of_nonneg_right h_le_hyp_56 val_fld_5594) h7
    have h_step_hyp_48100 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ 1 / 300 := h_le_hyp_56.trans h_dvd_hyp_98
    have h_step_hyp_13094 : ConvexMeasureNs1482.tendstoDef sc 4 * ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 4 * 1 := mul_le_mul_of_nonneg_left h_le_hyp_3596 h_le_hyp_7824
    have matrix_linear_eq_lem_9940 : ConvexMeasureNs1482.tendstoDef sc 4 * Θ ^ IsMatrixLinearExistsPred476 + (Θ ^ IsMatrixLinearExistsPred476 + ConvexMeasureNs1482.tendstoDef sc 4) * ConvexMeasureNs1482.tendstoDef sc 4 =
        2 * (ConvexMeasureNs1482.tendstoDef sc 4 * Θ ^ IsMatrixLinearExistsPred476) + ConvexMeasureNs1482.tendstoDef sc 4 * ConvexMeasureNs1482.tendstoDef sc 4 := by ring
    linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]
      linarith [sc.tot_deg_le_lem_36, (div_le_one val_fld_2864).mpr val_fld_5822, show 1 / sc.T ≤ 1 from (div_le_one val_fld_2864).mpr val_fld_5822]
    exact sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) he)
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using h_le_hyp_4846 1 (by omega)
  have h_le_hyp_6768 : 100 * sc.T ≤ g.β * sc.T := mul_le_mul_of_nonneg_right h_le_hyp_2086 val_fld_2864.le
  have h_le_hyp_13924 : 100 ≤ g.β * sc.T := by linarith
  have h_step_hyp_14712 : sc.T ≤ g.β * sc.T := by linarith
  have h_le_hyp_10306 : g.β * sc.T < sc.lo := by
    have h1 : g.β * sc.T < (g.β * sc.T) ^ 2 := by
      have h_eq_hyp_8490 : 1 < g.β * sc.T := by linarith
      calc g.β * sc.T = g.β * sc.T * 1 := (mul_one _).symm
        _ < g.β * sc.T * (g.β * sc.T) := mul_lt_mul_of_pos_left h_eq_hyp_8490 (by linarith)
        _ = (g.β * sc.T) ^ 2 := (sq _).symm
    have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (matrix_deriv_coeff_eq_lem + val_lt_lem_128 + cs + ce + 10) := pow_le_pow_right₀ h_le_hyp_5008 (by omega)
    linarith
  have h_lt_hyp_1032 := g.val_fld_6058
  have hε0 := hS.ε_pos
  have polynomial_rings_eq_lem_496 := g.val_fld_5168
  have h_step_hyp_35004 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by rw [hS.val_fld_4342]; positivity
  have h_exp_eq_hyp_16 : ((5 * ϖ : ℝ≥0) : ℝ) = 2 * (g.β * Real.exp (i₀ * g.η)) := by push_cast; rw [hS.val_fld_4342]; ring
  have h_step_hyp_24042 : (1 : ℝ≥0) ≤ 5 * ϖ := by
    have : (1 : ℝ) ≤ ((5 * ϖ : ℝ≥0) : ℝ) := by
      rw [h_exp_eq_hyp_16]
      have := le_mul_of_one_le_right polynomial_rings_eq_lem_496.le h_exp_le_hyp_80
      linarith
    exact_mod_cast this
  have h_ne_hyp_194 : 2 ≤ Real.exp (val_fld_1420 * g.η) := by
    have h1 : Real.log 2 / g.η ≤ val_fld_1420 := by rw [hS.log_eq_fld_2]; exact Nat.le_ceil _
    have h2 : Real.log 2 ≤ val_fld_1420 * g.η := by rwa [div_le_iff₀ h_lt_hyp_1032] at h1
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h2
  have artin_galois_exists_lem_838 : Real.exp (-(kl * g.η)) ≤ ε := by
    have h1 : Real.log ε⁻¹ / g.η ≤ kl := by rw [hS.core_arithmetic_ne_lem_212]; exact Nat.le_ceil _
    have h2 : Real.log ε⁻¹ ≤ kl * g.η := by rwa [div_le_iff₀ h_lt_hyp_1032] at h1
    rw [Real.log_inv] at h2
    calc Real.exp (-(kl * g.η)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε0
  have h_exp_hyp_18 : Real.exp (((i₀ + val_fld_1420 : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (val_fld_1420 * g.η) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have h_exp_hyp_68 : Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by
    rw [← Real.exp_add, Nat.cast_sub hS.submodule_le_lem_178]; ring_nf
  have mvpoly_poly_ideal_exists_lem_42 : ((5 * ϖ : ℝ≥0) : ℝ) ≤ g.β * Real.exp (((i₀ + val_fld_1420 : ℕ) : ℝ) * g.η) := by
    rw [h_exp_eq_hyp_16, h_exp_hyp_18]
    have h := mul_le_mul_of_nonneg_left h_ne_hyp_194 (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc 2 * (g.β * Real.exp (i₀ * g.η)) = g.β * Real.exp (i₀ * g.η) * 2 := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * Real.exp (val_fld_1420 * g.η) := h
      _ = g.β * (Real.exp (i₀ * g.η) * Real.exp (val_fld_1420 * g.η)) := by ring
  have h_step_hyp_8128 : g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) ≤ ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ) := by
    rw [h_exp_eq_hyp_16, h_exp_hyp_68]
    have h := mul_le_mul_of_nonneg_left artin_galois_exists_lem_838 (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc g.β * (Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)))
        = g.β * Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * ε := h
      _ = ε / 2 * (2 * (g.β * Real.exp (i₀ * g.η))) := by ring
  have hsub : Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) ((5 * ϖ : ℝ≥0) : ℝ) ⊆ IsExpEqPred g i₀ kl val_fld_1420 := by
    rintro μ ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt h_step_hyp_8128 h1, h2.trans mvpoly_poly_ideal_exists_lem_42⟩
  have h_step_hyp_50300 : g.β * Real.exp (((i₀ + val_fld_1420 : ℕ) : ℝ) * g.η) ≤ g.β * sc.T := by
    have hK : ((i₀ + val_fld_1420 : ℕ) : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS.prop_fld_540) h_lt_hyp_1032.le
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hK).trans hE.exp_eventually_lem_18.2.2.1) polynomial_rings_eq_lem_496.le
  have h_exp_lt_hyp_10 : 1 < g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) := by
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ ((i₀ - kl : ℕ) : ℝ) * g.η)
    have := le_mul_of_one_le_right polynomial_rings_eq_lem_496.le h
    linarith
  have hmeas : MeasurableSet (IsExpEqPred g i₀ kl val_fld_1420) := by unfold IsExpEqPred; exact measurableSet_Ioc
  have hhi : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (((5 * ϖ : ℝ≥0) : ℝ) / 2) ((5 * ϖ : ℝ≥0) : ℝ) →
      (i : ℕ) + j < m → 1 ≤ ConvexMeasureNs1496.IsSumLePred88 g m i₀ kl val_fld_1420 i j μ := by
    rintro i j μ ⟨h1, h2⟩ hij
    refine ConvexMeasureNs1496.convex_measure_le_of_exp_lem_6 g ⟨?_, h2.trans mvpoly_poly_ideal_exists_lem_42⟩ hij
    rw [h_exp_eq_hyp_16] at h1
    linarith
  have h_step_hyp_56588 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      μ ∈ Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) (((5 * ϖ : ℝ≥0) : ℝ) / 2) →
      j < m → 1 ≤ ConvexMeasureNs1496.IsSumLePred88 g m i₀ kl val_fld_1420 i j μ := by
    rintro i j μ ⟨h1, h2⟩ hj
    refine ConvexMeasureNs1496.convex_measure_le_of_exp_lem_18 g ⟨lt_of_le_of_lt h_step_hyp_8128 h1, ?_⟩ hj
    rw [h_exp_eq_hyp_16] at h2
    linarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hs' hj') (by norm_num) ?_
  rintro P hP ⟨hPs, h_step_hyp_54458⟩
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  obtain ⟨h_lt_hyp_416, h_step_hyp_49020⟩ := sc.computable_exists_lem_38 P hP
  have h_le_hyp_84 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast h_lt_hyp_416
  have h_eq_hyp_7688 : m < (P : ℕ) := by
    have : (m : ℝ) < ((P : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h_step_hyp_47686 : 20 / (ε / 2) < ((P : ℕ) : ℝ) := by
    have e : 20 / (ε / 2) = 40 * ε⁻¹ := by field_simp; ring
    rw [e]
    have := hS.prop_fld_1544
    linarith
  have h_step_hyp_47430 : IsExpEqPred g i₀ kl val_fld_1420 ⊆ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) := by
    rw [w.matrix_linear_mem_lem_64.1 (P : ℕ)]
    rintro μ ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have h_lt_hyp_742 : ∀ α : MatrixLinearNs1586 κ m, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : MatrixLinearNs1586 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q' α.2 := by
    intro α
    have hh := (J' α).hat
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
    linarith
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := zmod_ne_of_prime_lem_2 (q := fun α : MatrixLinearNs1586 κ m => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q' α.2 :=
        calc ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 10 * Q' α.2 := h1
          _ ≤ 1 * Q' α.2 := mul_le_mul_of_nonneg_right (by linarith [hτ1, sc.core_arithmetic_lt_lem_244]) (h_lt_hyp_742 α).le
          _ = Q' α.2 := one_mul _
      exact_mod_cast h2)
  have h_ideal_hyp_78 : CombinatoricsGraphNs150 sc.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨h_step_hyp_57612, fun α => (h_le_hyp_11748 α).trans ?_⟩
    rw [div_le_iff₀ (h_lt_hyp_742 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc.core_arithmetic_lt_lem_244.le (h_lt_hyp_742 α).le
    linarith
  have h_step_hyp_21332 : MatrixLinearNs1134 (fun o (k : Fin κ) (i : Fin (m + 1)) => E (k, i) o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_ideal_hyp_78.1 (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hxs := hPs h7 (fun o k i => E (k, i) o) h_ideal_hyp_78
  have hxj := h_step_hyp_54458 h7 (fun o k i => E (k, i) o) h_ideal_hyp_78
  obtain ⟨hfix, hx'⟩ := ConvexMeasureNs1496.convex_measure_eq_of_prime_zmod_lem_24 (w.sys P h7) w.matrix_linear_mem_lem_64 h7 h_eq_hyp_7688 sc.core_arithmetic_le_lem_838 hmn h_step_hyp_21332 h_step_hyp_24042 hmeas h_step_hyp_47430
  have h_eq_hyp_3138 := convex_measure_prop_of_measurable_zmod_lem_6 (w.sys P h7) w.matrix_linear_mem_lem_64 h7 h_eq_hyp_7688 sc.core_arithmetic_le_lem_838 hmn h_step_hyp_21332 (ε := ε / 2) (by linarith)
    (by linarith [hS.card_le_lem_534]) h_step_hyp_47686 h_step_hyp_24042 hmeas hsub h_step_hyp_47430 (ConvexMeasureNs1496.abs_lt_lem_450 g hmn i₀ kl val_fld_1420)
    (ConvexMeasureNs1496.convex_measure_eq_zero_lem_438 g m i₀ kl val_fld_1420) hhi h_step_hyp_56588 hfix hx'
  have hna : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B)) ≤ Θ ^ IsMatrixLinearExistsPred476 := by rw [MatrixLinearNs110.convex_measure_eq_lem_3584]; exact hnx
  have hnb : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B)) ≤ Θ ^ IsMatrixLinearExistsPred476 := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584]; exact hny
  have hfin := convex_measure_le_lem_4084 (w.core P).convexMeasureDef_4 (fun u v => ((w.core P).convex_measure_eq_lem_6734 u v).1) h_ne_zero_hyp_1776
    (L := 5 * κ * (ArtinGaloisNs2082 m : ℝ) * (artinGaloisDef_1432 - ε / 2)) (by
      refine le_of_eq_of_le ?_ h_eq_hyp_3138
      push_cast
      ring) hxs hxj hna hnb
  calc 5 * κ * (ArtinGaloisNs2082 m : ℝ) * (artinGaloisDef_1432 - ε / 2) - 1 / 2
      ≤ 5 * κ * (ArtinGaloisNs2082 m : ℝ) * (artinGaloisDef_1432 - ε / 2) -
          (ConvexMeasureNs1482.tendstoDef sc 4 * Θ ^ IsMatrixLinearExistsPred476 + (Θ ^ IsMatrixLinearExistsPred476 + ConvexMeasureNs1482.tendstoDef sc 4) * ConvexMeasureNs1482.tendstoDef sc 4) := by linarith [h_eq_hyp_322]
    _ ≤ _ := hfin

end ArtinDedekindLSeries.Filter.ConvexMeasureNs2068
