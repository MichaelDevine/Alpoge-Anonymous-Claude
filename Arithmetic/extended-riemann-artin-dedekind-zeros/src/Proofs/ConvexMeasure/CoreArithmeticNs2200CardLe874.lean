module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1734ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1734SqrtLe162
public import Proofs.ConvexMeasure.ConvexMeasureNs1734ConvexMeasureLe
public import Proofs.CoreArithmetic.ConvexMeasureNs1734LogLe756
public import Proofs.ConvexMeasure.ConvexMeasureNs1734ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1734ProdMem128
public import Proofs.ConvexMeasure.ConvexMeasureNs1734SqrtLe86
public import Proofs.ConvexMeasure.ConvexMeasureNs1734ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

set_option maxHeartbeats 800000 in
theorem card_le_lem_874 (hS : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.matrix_linear_prop_lem_860 a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → h_step_hyp_30626 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + convexMeasureDef_124 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ → (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : AbelianHeightsNs16 w sc h η (convexMeasureDef_650 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), ArtinGaloisStruct162 a ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) ∧
        WittSubspaceNs42 (e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 s.y) (R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
          (D + convexMeasureDef_124 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
          (o + 50 * h_step_hyp_30626 + 10 / t) := by
  classical
  obtain ⟨mvpoly_poly_coeff_le_lem_92, h_step_hyp_45124⟩ := ConvexMeasureNs1734.convex_measure_le_lem_3734 hS
  obtain ⟨cN, h_step_hyp_3060⟩ := ConvexMeasureNs1734.convex_measure_le_lem_3924 hS
  obtain ⟨CoreArithmeticNs2082, h_eq_hyp_7568⟩ := ConvexMeasureNs1734.prime_abs_sum_ne_zero_lem
  obtain ⟨h_le_hyp_6934, h_step_hyp_52294⟩ := ConvexMeasureNs1734.log_le_lem_756 CoreArithmeticNs2082 mvpoly_poly_coeff_le_lem_92 cN
  refine ⟨max (max mvpoly_poly_coeff_le_lem_92 cN) (max h_le_hyp_6934 1), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t D R o ε S S₁ h_step_hyp_30626
    hH h_le_hyp_8786 h_tendsto_hyp_58 hSup h_log_le_hyp_304 h_mem_hyp_3974 hfl matrix_linear_eq_lem_13028 h_ne_zero_hyp_434 h_le_hyp_6188 h_step_hyp_57702 h_step_hyp_12692 h_step_hyp_49210 hr hδr hRS val_fld_1746 hD0 h_mem_hyp_3828 h_step_hyp_37178 hM1 coreArithmeticDef_2740 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734
    h_step_hyp_54902 h_eq_hyp_6238 h_step_hyp_49896 h_card_lt_hyp val_fld_4958 s
  set c := max (max mvpoly_poly_coeff_le_lem_92 cN) (max h_le_hyp_6934 1) with hc
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_le_hyp_2026 : cN ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcU : h_le_hyp_6934 ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  letI : Fintype h_step_hyp_49496 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hH.polynomial_rings_exists_lem_300.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_log_height_hyp_12 : 100 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]
    refine le_trans ?_ hT
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 100
      _ ≤ 10 ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith [h_le_hyp_8786.log_le_lem_1572]
  have h_step_hyp_45072 : 1 ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := le_trans h_step_hyp_45072 h_tendsto_hyp_58
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith [h_le_hyp_8786.polynomial_rings_le_lem_1844]
  have h_step_hyp_20636 : lam = k * (t : ℝ) := hH.log_abs_sum_mem_lem_4
  have prop_fld_1940 : 3 ≤ k := hH.artin_galois_le_lem_1336
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have h_norm_lt_hyp_22 : 16 * h ≤ k * (t : ℝ) := h_step_hyp_20636 ▸ hH.convex_measure_le_lem_2478
  have prop_fld_1244 : 0 ≤ h_step_hyp_30626 := le_trans (one_div_nonneg.2 (by linarith [hr.prop_fld_2148])) hr.prop_fld_1112
  have h_le_hyp_13276 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le (by linarith [hr.prop_fld_2148])]
    linarith [Real.exp_one_lt_d9, hr.prop_fld_2148]
  have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.prop_fld_1016])
  have abs_sum_le_lem_246 : (0 : ℕ) < k := core_arithmetic_exists_lem_758
  have h_le_hyp_3378 : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, abs_sum_le_lem_246⟩
    have : (1 : ℝ) ≤ ν ⟨0, abs_sum_le_lem_246⟩ := by exact_mod_cast h1.1
    linarith [h1.2]
  have h_le_hyp_12368 : 0 ≤ o₁ sc := by unfold o₁ ConvexMeasureNs1482.tendstoDef; positivity
  have h_le_hyp_1890 : o₁ sc ≤ 1 := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (neg_nonpos.2 (by positivity))
  have hA1 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.ideal_prime_card_le_lem_2
  have hA2 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.core_arithmetic_le_lem_2526
  have h_ne_zero_hyp_420 : 0 ≤ ∑ π, ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.up π))).wt η m k₀ k₁ - (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold AbelianHeightsNs136.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun IsCoreArithmeticLePred110 _ => ?_
    have hd : 0 ≤ Real.exp ((IsCoreArithmeticLePred110 + 1) * η) - Real.exp (IsCoreArithmeticLePred110 * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [hH.val_fld_6058]))
    refine mul_le_mul_of_nonneg_right ?_ hd
    have matrix_linear_eq_lem_8968 := (hH.CombinatoricsGraphNs350 π IsCoreArithmeticLePred110).1
    by_cases h1 : j < f (e.lo π) IsCoreArithmeticLePred110
    · have h2 : j < f (e.up π) IsCoreArithmeticLePred110 := lt_of_lt_of_le h1 matrix_linear_eq_lem_8968
      simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h1, h2]
    · simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h1]
  have polynomial_rings_lt_lem_106 : 1 ≤ a := hH.convex_measure_eq_zero_lem_160.1
  have h_log_le_hyp_940 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast polynomial_rings_lt_lem_106)
  have h_le_hyp_7788 : 0 ≤ Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ := by positivity
  have h_ne_zero_hyp_538 : 0 ≤ convexMeasureDef_124 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    unfold convexMeasureDef_124
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) infPlaceFinPlaceDiscrDef) h_ne_zero_hyp_420) h_log_le_hyp_940) ?_
    have h_le_hyp_11608 : 0 ≤ lam := by rw [h_step_hyp_20636]; positivity
    have : 0 ≤ Real.sqrt (k * lam * h * ϖ) := Real.sqrt_nonneg _
    have core_arithmetic_eq_lem_23628 : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := by positivity
    have h_eq_hyp_7168 : 0 ≤ Θ ^ c := by positivity
    have h_le_hyp_14512 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.val_fld_6058.le _
    have : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_nonneg h_le_hyp_11608 (by positivity)
    positivity
  have h_log_le_hyp_388 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hS0
  have h_le_hyp_9280 : R ≤ S₁ / 2 := by linarith
  have h_le_hyp_2784 : D ≤ S / 10 ^ 10 := by linarith
  have h_step_hyp_14068 : 0 ≤ R := by
    obtain ⟨X₁, -, -, hX₁, -⟩ := disjoint_exists_lem_62 (Box q) ∅
    obtain ⟨y', hy', -⟩ := s.rat X₁ hX₁
    exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.tensor_liouville_le_lem_6 hy'.range (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_2252 _)
  have h_le_hyp_7742 : η ≤ 1 / 100 := by
    refine le_trans h_le_hyp_8786.prop_fld_1322 ?_
    have : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by have h_step_hyp_59336 : (1 : ℝ) ≤ c := (by exact_mod_cast hc1); linarith)
    rw [Real.rpow_neg_one] at this
    have : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [h_le_hyp_8786.log_le_lem_1572])
    linarith
  obtain ⟨X₀, -, -, h_step_hyp_40824, -⟩ := disjoint_exists_lem_62 (Box q) ∅
  obtain ⟨D', zmodZmodDef_144, h_eq_hyp_2228, hcmp⟩ := h_step_hyp_45124 c h_eq_zero_hyp_128 hH h_le_hyp_8786 h_tendsto_hyp_58 hSup (fun α => (h_eq_hyp_6238 α).1) h_step_hyp_49896 h_card_lt_hyp val_fld_4958
    (fun α => (hfl α).2.1) h_step_hyp_57702 h_le_hyp_6188 h_step_hyp_49210 s X₀ h_step_hyp_40824
  obtain ⟨b, R₀, hb1, h_step_hyp_29220, h_le_hyp_3638, h_le_hyp_11810, h_step_hyp_9954, hfin⟩ := h_step_hyp_52294 c hcU (D := D) h_log_height_hyp_12 h_le_hyp_8786.log_le_lem_1572 h_le_hyp_8786.prop_fld_1010 h_le_hyp_8786.polynomial_rings_le_lem_1844 h_tendsto_hyp_58
    hH.matrix_linear_le_lem_810 h_norm_lt_hyp_22 prop_fld_1940 hH.mvpoly_poly_le_lem_180 h_le_hyp_8786.prop_fld_2004 h_le_hyp_8786.prop_fld_1322 hH.combinatorics_graph_le_lem_480 hH.combinatorics_graph_le_lem_1412 hH.prop_fld_518 hH.val_fld_5384 h_step_hyp_54902 h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 hδr hε0 prop_fld_734
    hM1 h_ne_zero_hyp_434 matrix_linear_eq_lem_13028 h_step_hyp_57702 h_le_hyp_6188 h_step_hyp_14068 h_step_hyp_12692 h_le_hyp_13276 h_step_hyp_37178 h_le_hyp_3378 h_step_hyp_49210 h_le_hyp_12368 h_le_hyp_1890 hA1 hA2 h_ne_zero_hyp_420 polynomial_rings_lt_lem_106 hH.artin_galois_le_lem_954
  have hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * h_step_hyp_30626) + 4 ≤ R₀ := by
    have ho' : o ≤ 1 := le_trans h_le_hyp_1830 (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
    have prop_fld_1140 : h_step_hyp_30626 ≤ 1 / 10 := le_trans hδr (by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT))
    have hto : (t : ℝ) * (o + 3 * h_step_hyp_30626) ≤ (t : ℝ) * (13 / 10) := mul_le_mul_of_nonneg_left (by linarith) matrix_linear_exists_lem_1318.le
    have key : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * h_step_hyp_30626) + 4 =
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) + ((t : ℝ) * (o + 3 * h_step_hyp_30626) + 4 - 5 * t) := by
      ring
    have h_step_hyp_48100 : (10 : ℝ) ≤ sc.T :=
      le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT
    have h_le_hyp_1836 : (10 : ℝ) ≤ t := le_trans (le_trans h_step_hyp_48100 (le_self_pow₀ val_fld_5822 (by omega))) h_tendsto_hyp_58
    rw [key]
    linarith
  obtain ⟨hasDerivDef_8, hz, h_step_hyp_30072, hDz, h_norm_lt_hyp_44, h_mem_hyp_2010⟩ := ConvexMeasureNs1734.convex_measure_prop_of_log_inj_lem_30 e core_arithmetic_exists_lem_758 hH.inj core_arithmetic_eq_lem_1284 hr (fun α => (hfl α).2.1) matrix_linear_eq_lem_13028 val_fld_1746 h_le_hyp_9280
    h_le_hyp_2784 s.rat hR' X₀ h_step_hyp_40824
  obtain ⟨h_lt_hyp_82, val_fld_128⟩ := h_step_hyp_3060 c h_le_hyp_2026 hH h_le_hyp_8786 h_tendsto_hyp_58 hSup h_log_le_hyp_304 h_mem_hyp_3974 hfl matrix_linear_eq_lem_13028 h_ne_zero_hyp_434 h_le_hyp_6188 h_step_hyp_57702 h_step_hyp_12692 h_step_hyp_49210 hr hδr h_le_hyp_9280 val_fld_1746 h_le_hyp_2784 h_step_hyp_37178 hM1
    coreArithmeticDef_2740 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734 h_eq_hyp_6238 h_step_hyp_49896 h_card_lt_hyp val_fld_4958 s R₀ h_le_hyp_3638 h_le_hyp_11810 X₀ h_step_hyp_40824 hasDerivDef_8 hz h_norm_lt_hyp_44
  obtain ⟨val_fld_2938, val_fld_4718, val_fld_4290, val_fld_2790⟩ := ConvexMeasureNs1734.sqrt_le_lem_162 hH h_le_hyp_7742
  have core_arithmetic_eq_lem_1694 : 2 ≤ k := by omega
  have h_le_hyp_11442 : (5 : ℝ) ≤ R₀ := by
    have hX : 0 ≤ R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5 := by linarith [h_le_hyp_7788]
    have h1 : (1 : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) :=
      mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1284 hX
    linarith
  have h_le_hyp_7686 : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ R₀ := by linarith
    exact_mod_cast this
  let F : CoreArithmeticNs1810.WittSubspaceNs1028 w.A k :=
    { E := matrixDetDef_88 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hH.inj) hasDerivDef_8 R₀ hz h_step_hyp_30072
        (Finset.univ.sup fun v => matrixMatrixDef_2 (matrixDef_26 (ν v)))
        (fun v => Finset.le_sup (f := fun v => matrixMatrixDef_2 (matrixDef_26 (ν v))) (Finset.mem_univ v))
      node := ν
      inj := hH.inj
      prop_fld_1092 := fun _ => rfl
      MatrixLinearNs1918 := R₀
      prop_fld_2390 := h_le_hyp_7686
      witt_subspace_eq_lem_1032 := fun _ => rfl
      two_le := core_arithmetic_eq_lem_1694 }
  have h_norm_lt_hyp_2 : ∀ v, ConvexMeasureNs2026.matrixMatrixDef_62 (F.E.g v) = ((ν v : ℚ), (1 : ℚ)) := by
    intro v
    show (-(matrixMatrixDef_262 ℚ (matrixDef_26 (ν v)) 0 1), matrixMatrixDef_262 ℚ (matrixDef_26 (ν v)) 0 0) = _
    rw [convex_measure_eq_of_matrix_lem_14, convex_measure_eq_of_matrix_lem_14]
    simp [matrixDef_26]
  have h_le_hyp_10986 : 2 ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h2 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h4 : (2 : ℝ) ^ (100 : ℝ) = 2 ^ (100 : ℕ) := by norm_cast
      rw [h4]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100)
        (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000)) hT)
    have h3 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    exact_mod_cast h2
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1734.IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T := by
    unfold ConvexMeasureNs1734.IsConvexMeasureExistsPred160
    have h_ne_zero_hyp_1776 := hH.prop_fld_518
    have a1 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) infPlaceFinPlaceDiscrDef) (NNReal.coe_nonneg t)) h_ne_zero_hyp_1776
    have a2 : 0 ≤ (Fintype.card σ : ℝ) * (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have a3 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ 2 / sc.T := div_nonneg (by positivity) val_fld_2864.le
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (by linarith [sq_nonneg h])
  have h_ne_zero_hyp_1456 : 0 ≤ ((t : ℝ) * (o + 3 * h_step_hyp_30626) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (ConvexMeasureNs1734.IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    have h_ne_zero_hyp_1776 := hH.prop_fld_518
    have mvpoly_poly_eq_lem_1986 : 0 ≤ (t : ℝ) * (o + 3 * h_step_hyp_30626) := mul_nonneg matrix_linear_exists_lem_1318.le (by linarith)
    have polynomial_rings_eq_lem_4406 : 0 ≤ (t : ℝ) * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) := by
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 20) val_fld_2864.le
      exact mul_nonneg (mul_nonneg matrix_linear_exists_lem_1318.le (by linarith)) (Real.sqrt_nonneg _)
    have polynomial_rings_eq_lem_3516 : 0 ≤ Real.sqrt (ConvexMeasureNs1734.IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hdist : ∀ v, dist (F.E.z v) (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.matrixMatrixDef_62 (F.E.g v))) ≤ ((t : ℝ) * (o + 3 * h_step_hyp_30626) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (ConvexMeasureNs1734.IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    intro v
    rw [h_norm_lt_hyp_2 v]
    have h0 := dist_triangle (hasDerivDef_8 v) (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀)
      (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((ν v : ℚ), (1 : ℚ)))
    have h1 := h_norm_lt_hyp_44 v
    have h2 := hcmp v
    show dist (hasDerivDef_8 v) _ ≤ _
    linarith
  have h_ne_zero_hyp_124 : 1 ≤ ⌈Hn⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Hn⌉₊ : ℝ) := le_trans h_le_hyp_3378 (Nat.le_ceil Hn)
    exact_mod_cast this
  have h_abs_le_hyp_188 : ∀ v, |F.node v| ≤ ((⌈Hn⌉₊ : ℕ) : ℤ) := by
    intro v
    have h1 := hH.nodes v
    have h2 : ((ν v : ℤ) : ℝ) ≤ ((⌈Hn⌉₊ : ℕ) : ℝ) := le_trans h1.2 (Nat.le_ceil Hn)
    show |ν v| ≤ _
    rw [abs_of_nonneg (by linarith [h1.1] : (0 : ℤ) ≤ ν v)]
    exact_mod_cast h2
  obtain ⟨IsMvpolyPolyLtPred22, hw⟩ := h_eq_hyp_7568 w.A w.d k F a ⌈Hn⌉₊ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ D' b (ConvexMeasureNs1734.IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ((t : ℝ) * (o + 3 * h_step_hyp_30626) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (ConvexMeasureNs1734.IsConvexMeasureExistsPred160 mvpoly_poly_coeff_le_lem_92 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) polynomial_rings_lt_lem_106 h_ne_zero_hyp_124 h_abs_le_hyp_188
    (fun w' v => coreArithmeticDef_2740 w' v) h_le_hyp_10986 hb1 (dvd_mul_of_dvd_right h_step_hyp_29220 2) (fun v => by rw [h_norm_lt_hyp_2 v]; exact zmodZmodDef_144 v)
    h_ne_zero_hyp_1456 h_step_hyp_51018 hdist h_eq_hyp_2228
  have h_subset_hyp_210 := ConvexMeasureNs1734.sqrt_le_lem_86 F (ϱ := (t : ℝ) * (Real.sqrt (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f))) + (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) h_lt_hyp_82
  have h_eq_hyp_5872 : ∑ v, w.d.D (hasDerivDef_8 v) ≤ k * t * (D + S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (hasDerivDef_8 v) ≤ ∑ _v : Fin k, (t : ℝ) * (D + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hDz v
      _ = k * t * (D + S₁ ^ 6 * Real.log S) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h_prod_hyp_16 := hfin (∑ v, w.d.D (hasDerivDef_8 v)) F.CoreArithmeticNs3758 (norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((1 : ℚ), 0))) (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_650 A f))) (PolynomialRingsNs34.sumDef_196 sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f)))
    (S₁ ^ 6 * Real.log S) h_eq_hyp_5872 h_subset_hyp_210 (convex_measure_eq_zero_lem_728 _) (by rw [← h_step_hyp_20636]; exact val_fld_128) val_fld_2938 val_fld_4718 val_fld_4290 (by rw [← h_step_hyp_20636]; exact val_fld_2790)
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < k * t := mul_pos (by exact_mod_cast core_arithmetic_exists_lem_758) matrix_linear_exists_lem_1318
  have h_deriv_hyp_20 : w.d.D (F.E.convex_measure_eq_lem_120 (((F.IsConvexMeasureExistsPred2 a IsMvpolyPolyLtPred22).1 : ℚ), ((F.IsConvexMeasureExistsPred2 a IsMvpolyPolyLtPred22).2 : ℚ))) / (k * t) ≤
      D + S₁ ^ 6 * Real.log S + convexMeasureDef_124 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    refine le_trans ((div_le_div_iff_of_pos_right core_arithmetic_eq_lem_17526).2 hw) (le_trans h_prod_hyp_16 (le_of_eq ?_))
    unfold convexMeasureDef_124
    rw [h_step_hyp_20636]
    ring
  have hcop : IsCoprime ((a : ℤ) * ν IsMvpolyPolyLtPred22 + 1) (a : ℤ) := ⟨1, -ν IsMvpolyPolyLtPred22, by ring⟩
  have h_step_hyp_45514 : ∀ v, matrixDef_26 (ν v) 0 0 * ((a : ℤ) * ν IsMvpolyPolyLtPred22 + 1) + matrixDef_26 (ν v) 0 1 * (a : ℤ) ≠ 0 := by
    intro v hc
    apply coreArithmeticDef_2740 IsMvpolyPolyLtPred22 v
    simp [matrixDef_26] at hc
    linear_combination hc
  have h_step_hyp_39576 : (injDef_72 hH.inj hasDerivDef_8 R₀ hz).matrixLinearDef_38.convex_measure_eq_lem_120 ((((a : ℤ) * ν IsMvpolyPolyLtPred22 + 1 : ℤ) : ℚ), ((a : ℤ) : ℚ)) =
      F.E.convex_measure_eq_lem_120 (((F.IsConvexMeasureExistsPred2 a IsMvpolyPolyLtPred22).1 : ℚ), ((F.IsConvexMeasureExistsPred2 a IsMvpolyPolyLtPred22).2 : ℚ)) :=
    ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ (convex_measure_prop_of_matrix_det_lem_2 (submoduleZmodDef_2 := fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
      (convex_measure_ne_of_inj_lem hH.inj) (p := ((a : ℤ) * ν IsMvpolyPolyLtPred22 + 1, (a : ℤ))) hcop h_step_hyp_45514 hasDerivDef_8 R₀ hz)
  have h_le_hyp_1434 : IsInjNeZeroPred ν ((a : ℤ) * ν IsMvpolyPolyLtPred22 + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.mp hcop, fun v hc => coreArithmeticDef_2740 IsMvpolyPolyLtPred22 v ?_⟩
    dsimp only at hc
    linear_combination hc
  have h_mem_hyp_1494 := h_mem_hyp_2010 ((a : ℤ) * ν IsMvpolyPolyLtPred22 + 1, (a : ℤ)) h_le_hyp_1434
  have h_le_hyp_12520 : WittSubspaceNs42 (polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj ((a : ℤ) * ν IsMvpolyPolyLtPred22 + 1, (a : ℤ)) t R₀ fun v => e.IsLogNeZeroPred (ν v) s.y)
      (R + 300 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S + convexMeasureDef_124 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t) (o + 3 * h_step_hyp_30626 + 10 / t) :=
    witt_subspace_prop_lem_1006 h_mem_hyp_1494 (by linarith [h_step_hyp_9954])
      ((congrArg (fun x => w.d.D x / ((k : ℝ) * t)) h_step_hyp_39576).trans_le h_deriv_hyp_20) le_rfl
  have cardDef_78 := ConvexMeasureNs1734.convex_measure_prop_of_log_inj_lem_28 e hH.convex_measure_eq_zero_lem_160 hH.artin_galois_le_lem_954 hH.inj (ν IsMvpolyPolyLtPred22) hr (fun α => (hfl α).2.2) matrix_linear_eq_lem_13028 val_fld_1746 hM1
    (by linarith [hRS, hr.prop_fld_2148]) (by linarith [h_mem_hyp_3828, h_log_le_hyp_388, hr.prop_fld_1016]) h_le_hyp_12520
  refine ⟨ν IsMvpolyPolyLtPred22, R₀, ⟨by linarith [(hH.nodes IsMvpolyPolyLtPred22).1], (hH.nodes IsMvpolyPolyLtPred22).2, fun v => coreArithmeticDef_2740 IsMvpolyPolyLtPred22 v⟩, h_le_hyp_3638, h_le_hyp_11810, ?_⟩
  exact witt_subspace_prop_lem_1006 cardDef_78 (by linarith) (by linarith [h_log_le_hyp_388]) (by linarith [prop_fld_1244])

end ArtinDedekindLSeries.CoreArithmeticNs2200
