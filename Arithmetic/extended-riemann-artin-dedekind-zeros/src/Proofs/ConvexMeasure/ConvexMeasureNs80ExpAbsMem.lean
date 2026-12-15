module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

private theorem exp_abs_mem_lem {A : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.ConvexMeasureSitesNs2 m k₀ k₁) {h η : ℝ} (hh : h ≠ 0)
    (hη : η ≠ 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) (coeff_ne_zero_of_val_lem : A.convex_measure_eq_lem_2594 h η j μ ≠ 0) :
    μ ∈ Set.Icc (|h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)))
      (|h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) := by
  set K : ℝ := |(k₀ : ℝ)| + |(k₁ : ℝ)| + 1 with hK
  have hne' : A j (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
    intro h0
    apply coeff_ne_zero_of_val_lem
    simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ, ↓reduceIte, h0]
  have hk := hA.2.2.2 j _ hne'
  set x := Real.log (μ / h) / η with hx
  have hc1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have norm_le_lem_26 : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
  have core_arithmetic_exists_lem_758 : ((k₀ : ℤ) : ℝ) ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hk.1
  have schemes_curves_mem_lem_272 : ((⌈x⌉ - 1 : ℤ) : ℝ) < ((k₁ : ℤ) : ℝ) := by exact_mod_cast hk.2
  push_cast at core_arithmetic_exists_lem_758 schemes_curves_mem_lem_272
  have hxK : |x| ≤ K := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (k₀ : ℝ), abs_nonneg (k₁ : ℝ)]
    · linarith [le_abs_self (k₁ : ℝ), abs_nonneg (k₀ : ℝ)]
  have diff_on_diff_exists_lem_8 : Real.log (μ / |h|) = x * η := by
    rw [hx, div_mul_cancel₀ _ hη, ← Real.log_abs (μ / h), abs_div, abs_of_pos hμ]
  have hL : |Real.log (μ / |h|)| ≤ K * |η| := by
    rw [diff_on_diff_exists_lem_8, abs_mul]
    exact mul_le_mul_of_nonneg_right hxK (abs_nonneg η)
  rw [abs_le] at hL
  have infPlaceFinPlaceDiscrDef : 0 < |h| := abs_pos.mpr hh
  have hy : 0 < μ / |h| := div_pos hμ infPlaceFinPlaceDiscrDef
  have h1 : Real.exp (-(K * |η|)) ≤ μ / |h| := by
    rw [← Real.le_log_iff_exp_le hy]; exact hL.1
  have h2 : μ / |h| ≤ Real.exp (K * |η|) := by
    rw [← Real.log_le_iff_le_exp hy]; exact hL.2
  constructor
  · rw [le_div_iff₀ infPlaceFinPlaceDiscrDef] at h1; linarith
  · rw [div_le_iff₀ infPlaceFinPlaceDiscrDef] at h2; linarith

private theorem measurable_le_lem_38 (A : AbelianHeightsNs136) (h η : ℝ) (j : ℕ) : Measurable (A.convex_measure_eq_lem_2594 h η j) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (fun t : ℤ => A j (t - 1))).comp
    ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)).ceil)

private theorem convex_measure_eq_lem_162 (A : AbelianHeightsNs136) {h η : ℝ} (hz : h = 0 ∨ η = 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    A.convex_measure_eq_lem_2594 h η j μ = A j (-1) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  rw [ite_eq_left_iff.mpr (fun h => absurd hμ h)]
  rcases hz with rfl | rfl <;> simp

private theorem convex_measure_le_lem_4188 {A B : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.ConvexMeasureSitesNs2 m k₀ k₁) (hB : B.ConvexMeasureSitesNs2 m k₀ k₁)
    (h η : ℝ) (n : ℕ) : 0 ≤ ConvexMeasureNs1482.zmodDef_336 n (A.convex_measure_eq_lem_2594 h η) (B.convex_measure_eq_lem_2594 h η) := by
  have h_val_hyp_138 : ∀ (C : AbelianHeightsNs136), C.ConvexMeasureSitesNs2 m k₀ k₁ → ∀ j μ, (C.convex_measure_eq_lem_2594 h η j μ : ℝ) ≤ 1 := by
    intro C hC j μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact_mod_cast hC.2.1 j _
    · simp
  have key : ∀ j, 2 * ∫ μ in Set.Ioi (0 : ℝ), (A.convex_measure_eq_lem_2594 h η j μ : ℝ) * B.convex_measure_eq_lem_2594 h η j μ / μ ≤
      (∫ μ in Set.Ioi (0 : ℝ), (A.convex_measure_eq_lem_2594 h η j μ : ℝ) * A.convex_measure_eq_lem_2594 h η j μ / μ) +
        ∫ μ in Set.Ioi (0 : ℝ), (B.convex_measure_eq_lem_2594 h η j μ : ℝ) * B.convex_measure_eq_lem_2594 h η j μ / μ := by
    intro j
    by_cases hz : h = 0 ∨ η = 0
    · have e : ∀ C D : AbelianHeightsNs136, ∫ μ in Set.Ioi (0 : ℝ), (C.convex_measure_eq_lem_2594 h η j μ : ℝ) * D.convex_measure_eq_lem_2594 h η j μ / μ =
          ((C j (-1) : ℝ) * D j (-1)) * ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ := by
        intro C D
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
        simp only [convex_measure_eq_lem_162 C hz j μ hμ, convex_measure_eq_lem_162 D hz j μ hμ]
        ring
      rw [e A B, e A A, e B B]
      have hI : 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ :=
        setIntegral_nonneg measurableSet_Ioi fun μ hμ => inv_nonneg.mpr (le_of_lt hμ)
      nlinarith [mul_nonneg (sq_nonneg ((A j (-1) : ℝ) - B j (-1))) hI]
    · rw [not_or] at hz
      obtain ⟨hh, hη⟩ := hz
      set a0 : ℝ := |h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) with ha0
      set matrix_linear_eq_lem_4104 : ℝ := |h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|) with polynomial_rings_eq_lem_496
      have h_lt_hyp_1776 : 0 < a0 := mul_pos (abs_pos.mpr hh) (Real.exp_pos _)
      have hint : ∀ C D : AbelianHeightsNs136, C.ConvexMeasureSitesNs2 m k₀ k₁ → D.ConvexMeasureSitesNs2 m k₀ k₁ →
          IntegrableOn (fun μ => (C.convex_measure_eq_lem_2594 h η j μ : ℝ) * D.convex_measure_eq_lem_2594 h η j μ / μ) (Set.Ioi 0) := by
        intro C D hC hD
        have hg : Integrable ((Set.Icc a0 matrix_linear_eq_lem_4104).indicator fun _ => a0⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((continuousOn_const (c := a0⁻¹)).integrableOn_Icc.integrable_indicator measurableSet_Icc).restrict
        refine hg.mono' ?_ ?_
        · exact ((((measurable_le_lem_38 C h η j).coe_nnreal_real).mul
            ((measurable_le_lem_38 D h η j).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
          have hμ' : (0 : ℝ) < μ := hμ
          by_cases hc : C.convex_measure_eq_lem_2594 h η j μ = 0
          · simp only [hc, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr h_lt_hyp_1776.le) μ
          · have hmem := exp_abs_mem_lem hC hh hη j μ hμ' hc
            rw [Set.indicator_of_mem hmem]
            have core_arithmetic_mem_lem_832 : (0 : ℝ) ≤ C.convex_measure_eq_lem_2594 h η j μ := NNReal.coe_nonneg _
            have hdn : (0 : ℝ) ≤ D.convex_measure_eq_lem_2594 h η j μ := NNReal.coe_nonneg _
            have hc1 := h_val_hyp_138 C hC j μ
            have core_arithmetic_eq_lem_3242 := h_val_hyp_138 D hD j μ
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg core_arithmetic_mem_lem_832 hdn) hμ'.le)]
            calc (C.convex_measure_eq_lem_2594 h η j μ : ℝ) * D.convex_measure_eq_lem_2594 h η j μ / μ ≤ 1 / μ :=
                  div_le_div_of_nonneg_right (by nlinarith) hμ'.le
              _ ≤ 1 / a0 := one_div_le_one_div_of_le h_lt_hyp_1776 hmem.1
              _ = a0⁻¹ := one_div a0
      have hAB := hint A B hA hB
      rw [← integral_add (hint A A hA hA) (hint B B hB hB), ← integral_const_mul]
      refine setIntegral_mono_on (hAB.const_mul 2) ((hint A A hA hA).add (hint B B hB hB))
        measurableSet_Ioi fun μ hμ => ?_
      have hμ' : (0 : ℝ) < μ := hμ
      have e : (A.convex_measure_eq_lem_2594 h η j μ : ℝ) * A.convex_measure_eq_lem_2594 h η j μ / μ + (B.convex_measure_eq_lem_2594 h η j μ : ℝ) * B.convex_measure_eq_lem_2594 h η j μ / μ -
          2 * ((A.convex_measure_eq_lem_2594 h η j μ : ℝ) * B.convex_measure_eq_lem_2594 h η j μ / μ) =
          ((A.convex_measure_eq_lem_2594 h η j μ : ℝ) - B.convex_measure_eq_lem_2594 h η j μ) ^ 2 / μ := by
        field_simp
        ring
      have : 0 ≤ ((A.convex_measure_eq_lem_2594 h η j μ : ℝ) - B.convex_measure_eq_lem_2594 h η j μ) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ'.le
      linarith
  unfold ConvexMeasureNs1482.zmodDef_336 sumIntegralDef
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ => key j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

private def convexMeasureDef_630 (A B : AbelianHeightsNs136) : AbelianHeightsNs136 := (1 / 2 : ℝ≥0) • (A + B)

private theorem convex_measure_prop_lem_878 {A B : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.ConvexMeasureSitesNs2 m k₀ k₁) (hB : B.ConvexMeasureSitesNs2 m k₀ k₁) :
    (convexMeasureDef_630 A B).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨hA1, hA2, val_fld_2980, val_fld_5760⟩ := hA
  obtain ⟨hB1, val_fld_2436, val_fld_5392, val_fld_3474⟩ := hB
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · intro i j hij
    simp only [convexMeasureDef_630, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hA1 k hij) (hB1 k hij)) (by positivity)
  · simp only [convexMeasureDef_630, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h1 := hA2 j k
    have h2 := val_fld_2436 j k
    calc (1 / 2 : ℝ≥0) * (A j k + B j k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 1 := by norm_num
  · simp [convexMeasureDef_630, val_fld_2980 j k hj, val_fld_5392 j k hj]
  · by_cases ha : A j k = 0
    · have hb : B j k ≠ 0 := by
        intro hb
        apply coeff_ne_zero_of_val_lem
        simp [convexMeasureDef_630, ha, hb]
      exact val_fld_3474 j k hb
    · exact val_fld_5760 j k ha

private theorem convex_measure_eq_lem_5178 (A B : AbelianHeightsNs136) (h η : ℝ) :
    (convexMeasureDef_630 A B).convex_measure_eq_lem_2594 h η = (1 / 2 : ℝ≥0) • (A.convex_measure_eq_lem_2594 h η + B.convex_measure_eq_lem_2594 h η) := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, convexMeasureDef_630, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem nat_deg_sum_iff_lem {T lo U : ℝ} {q : ℕ} (hq : q ≠ 0) (hT : (10 : ℝ) ^ 5000 ≤ T)
    (hlo : lo + 30 * Real.log T ≤ U) (h_mem_hyp_3974 : Real.log q + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have he : Real.exp 1 ≤ T := by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 := by
      calc (3 : ℝ) ≤ 10 := by norm_num
        _ = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (this.le.trans h3).trans hT
  have h_log_height_hyp_12 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]; exact he
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ val_fld_5822
  set X : ℝ := max (Real.exp lo) ((q : ℝ) * T ^ 10) with hX
  have hX1 : 1 ≤ X := le_trans (one_le_mul_of_one_le_of_one_le polynomial_rings_eq_lem_774 h_ne_zero_hyp_2010) (le_max_right _ _)
  have h_step_hyp_61424 : 0 < X := by linarith
  refine ⟨⌈X⌉₊, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ceil_pos.mpr h_step_hyp_61424).ne'
  · exact le_trans (le_max_right _ _) (Nat.le_ceil X)
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos lo) (le_max_left _ _)
      _ ≤ Real.log ⌈X⌉₊ := Real.log_le_log h_step_hyp_61424 (Nat.le_ceil X)
  · have hc : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
      have := Nat.ceil_lt_add_one h_step_hyp_61424.le
      linarith
    have hcpos : (0 : ℝ) < ⌈X⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr h_step_hyp_61424
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_diff_on_diff_hyp_36 : Real.log X ≤ max lo (Real.log q + 10 * Real.log T) := by
      rcases le_total (Real.exp lo) ((q : ℝ) * T ^ 10) with hm | hm
      · rw [hX, max_eq_right hm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        exact le_max_right _ _
      · rw [hX, max_eq_left hm, Real.log_exp]
        exact le_max_left _ _
    calc Real.log ⌈X⌉₊ ≤ Real.log (2 * X) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) h_step_hyp_61424.ne'
      _ ≤ U := by
        rcases le_total lo (Real.log q + 10 * Real.log T) with hm | hm
        · rw [max_eq_right hm] at h_diff_on_diff_hyp_36; linarith
        · rw [max_eq_left hm] at h_diff_on_diff_hyp_36; linarith

private theorem sqrt_le_lem_152 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    Real.sqrt (2 / sc.T + ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 50) ≤ o₁ sc := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set u : ℝ := o₁ sc with hu
  have hu0 : 0 ≤ u := by rw [hu, o₁, ConvexMeasureNs1482.tendstoDef]; positivity
  have h_val_le_hyp_16 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ u := by
    rw [hu, o₁, ConvexMeasureNs1482.tendstoDef, ConvexMeasureNs1482.tendstoDef]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_11598 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by rw [ConvexMeasureNs1482.tendstoDef]; positivity
  have hs : (10 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) val_fld_2864.le]
    calc (10 : ℝ) ^ 2 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  have hs0 : 0 < Real.sqrt sc.T := by linarith
  have hu2 : (Real.sqrt sc.T)⁻¹ ≤ u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg val_fld_2864.le, hu, o₁, ConvexMeasureNs1482.tendstoDef, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hTs : sc.T = Real.sqrt sc.T * Real.sqrt sc.T := (Real.mul_self_sqrt val_fld_2864.le).symm
  have h_step_hyp_50432 : 2 / sc.T ≤ u ^ 2 / 2 := by
    rw [hTs, div_le_iff₀ (by positivity)]
    have : 2 ≤ u ^ 2 / 2 * Real.sqrt sc.T * Real.sqrt sc.T := by
      have h1 : 1 ≤ u ^ 2 * Real.sqrt sc.T := by
        rw [inv_le_iff_one_le_mul₀ hs0] at hu2
        linarith [mul_comm (u ^ 2) (Real.sqrt sc.T)]
      nlinarith
    linarith
  have hsq : ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h_le_hyp_11598 h_val_le_hyp_16 2
  calc Real.sqrt (2 / sc.T + ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 50) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    _ = u := Real.sqrt_sq hu0

private theorem sqrt_card_sum_le_lem_4 {σ : Type} [Fintype σ] {d : σ → ℝ} {mvpoly_poly_det_exists_lem_2 κ : ℝ} (hd : ∀ α, 0 ≤ d α) (h_diff_on_diff_hyp_6 : 0 ≤ mvpoly_poly_det_exists_lem_2)
    (hκ : 0 ≤ κ) (hs : ∑ α, d α ≤ Fintype.card σ * mvpoly_poly_det_exists_lem_2 ^ 2) :
    Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ (mvpoly_poly_det_exists_lem_2 + κ) * Real.sqrt (Fintype.card σ) := by
  set M : ℝ := (Fintype.card σ : ℝ) with h_step_hyp_22732
  have prop_fld_1538 : 0 ≤ M := Nat.cast_nonneg _
  have hsq : ∀ α, Real.sqrt (d α) ^ 2 = d α := fun α => Real.sq_sqrt (hd α)
  have hcs : (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : σ => (1 : ℝ)) (fun α => Real.sqrt (d α))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsq] at this
    simpa [h_step_hyp_22732] using this
  have hS0 : 0 ≤ ∑ α, Real.sqrt (d α) := Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  have h_step_hyp_44948 : ∑ α, Real.sqrt (d α) ≤ M * mvpoly_poly_det_exists_lem_2 := by
    have h2 : (∑ α, Real.sqrt (d α)) ^ 2 ≤ (M * mvpoly_poly_det_exists_lem_2) ^ 2 := by
      calc (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := hcs
        _ ≤ M * (M * mvpoly_poly_det_exists_lem_2 ^ 2) := mul_le_mul_of_nonneg_left hs prop_fld_1538
        _ = (M * mvpoly_poly_det_exists_lem_2) ^ 2 := by ring
    nlinarith [h2, hS0, mul_nonneg prop_fld_1538 h_diff_on_diff_hyp_6]
  have matrix_linear_eq_lem_5150 : ∑ α, (Real.sqrt (d α) + κ) ^ 2 = ∑ α, d α + 2 * κ * ∑ α, Real.sqrt (d α) + M * κ ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, hsq, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, h_step_hyp_22732]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun α _ => by ring
  have hle : ∑ α, (Real.sqrt (d α) + κ) ^ 2 ≤ ((mvpoly_poly_det_exists_lem_2 + κ) * Real.sqrt M) ^ 2 := by
    rw [matrix_linear_eq_lem_5150, mul_pow, Real.sq_sqrt prop_fld_1538]
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_44948 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ)]
  calc Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ Real.sqrt (((mvpoly_poly_det_exists_lem_2 + κ) * Real.sqrt M) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = (mvpoly_poly_det_exists_lem_2 + κ) * Real.sqrt M := Real.sqrt_sq (mul_nonneg (add_nonneg h_diff_on_diff_hyp_6 hκ) (Real.sqrt_nonneg _))

theorem log_card_le_lem_14 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_hyp_30626 : ℝ}
    (P' : σ → AbelianHeightsNs136) (mvpoly_poly_det_exists_lem_2 : ℝ),
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e ≤ (sc.T ^ c)⁻¹ → ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ mvpoly_poly_det_exists_lem_2 → (∀ α, (P' α).ConvexMeasureSitesNs2 m k₀ k₁) →
    ∑ α, ConvexMeasureNs1482.zmodDef_336 sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P' α) ≤ Fintype.card σ * mvpoly_poly_det_exists_lem_2 ^ 2 →
    ∀ s : AbelianHeightsNs16 w sc h η P q D R o ε,
      ∃ s' : AbelianHeightsNs16 w sc h η P' q D R o (ε + mvpoly_poly_det_exists_lem_2 + o₁ sc), s'.y = s.y := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_hyp_30626 P' mvpoly_poly_det_exists_lem_2 hT _ hSup hP deriv_card_coeff_prop_lem _ _ _ _ _ _ _ h_mem_hyp_3974 h_le_hyp_15048 _ _
    hUT h_diff_on_diff_hyp_6 hP' hsum s
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    have h := h_le_hyp_15048
    simp only [Nat.cast_zero, zero_add] at h
    exact h
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hcell : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (q α) ((P' α).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ := fun α =>
    (hSup (P' α) (hP' α)).2 (q α) (deriv_card_coeff_prop_lem α) (by linarith [h_mem_hyp_3974 α])
  choose ζ' hζ' using hcell
  have h_step_hyp_47996 : ∀ α, MatrixLinearExpansionNs (s.ζ α).toConvexMeasureNs1988 (ζ' α).toConvexMeasureNs1988
      (Real.sqrt (ConvexMeasureNs1482.zmodDef_336 sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P' α)) +
        Real.sqrt (2 / sc.T + ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 50)) := by
    intro α X hX
    obtain ⟨Q, h_ne_zero_hyp_604, hQq, h_le_hyp_12914, h_le_hyp_1918⟩ :=
      nat_deg_sum_iff_lem (NeZero.ne (q α)) hT.1 hlo (h_mem_hyp_3974 α)
    have : NeZero Q := ⟨h_ne_zero_hyp_604⟩
    have h_log_le_hyp_1138 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hM := hSup (convexMeasureDef_630 (P α) (P' α)) (convex_measure_prop_lem_878 (hP α) (hP' α))
    rw [convex_measure_eq_lem_5178] at hM
    obtain ⟨CoreArithmeticNs896⟩ := (hSup (P α) (hP α)).1 Q h_le_hyp_12914 h_log_le_hyp_1138
    obtain ⟨IsAnalyticDetDerivLePred⟩ := (hSup (P' α) (hP' α)).1 Q h_le_hyp_12914 h_log_le_hyp_1138
    obtain ⟨MatrixLinearNs1444⟩ := hM.1 Q h_le_hyp_12914 h_log_le_hyp_1138
    obtain ⟨h_step_hyp_55514, h_step_hyp_7920⟩ := hM.2 (q α) (deriv_card_coeff_prop_lem α) (by linarith [h_mem_hyp_3974 α])
    exact ConvexMeasureNs1482.convex_measure_le_of_log_zmod_lem_12 hQq h_step_hyp_55370 hT CoreArithmeticNs896 IsAnalyticDetDerivLePred MatrixLinearNs1444 h_step_hyp_7920 (s.good α) (hζ' α) hX
  have hpi := MatrixLinearExpansionNs.coreArithmeticDef_34 (F := fun α => (s.ζ α).toConvexMeasureNs1988) (F' := fun α => (ζ' α).toConvexMeasureNs1988) h_step_hyp_47996
  have hd : ∀ α, 0 ≤ ConvexMeasureNs1482.zmodDef_336 sc.n (convexMeasureDef_770 h η P α) (convexMeasureDef_770 h η P' α) := fun α =>
    convex_measure_le_lem_4188 (hP α) (hP' α) h η sc.n
  have h_le_hyp_5262 : 0 ≤ Real.sqrt (2 / sc.T + ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 50) := Real.sqrt_nonneg _
  have hsq := sqrt_card_sum_le_lem_4 hd h_diff_on_diff_hyp_6 h_le_hyp_5262 hsum
  have hκ := sqrt_le_lem_152 hT
  refine ⟨{ ζ := ζ', good := hζ', y := s.y, rat := s.rat, sum_ne_zero_of_abs_lem := ?_ }, rfl⟩
  intro X hX
  have h1 := s.sum_ne_zero_of_abs_lem X hX
  have h2 := hpi X hX
  have prop_fld_1538 : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  calc dist (s.y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X)
      ≤ dist (s.y.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y X) +
        dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988).Y X) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ) + (mvpoly_poly_det_exists_lem_2 + Real.sqrt (2 / sc.T + ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 50)) *
        Real.sqrt (Fintype.card σ) := add_le_add h1 (h2.trans hsq)
    _ ≤ (ε + mvpoly_poly_det_exists_lem_2 + o₁ sc) * Real.sqrt (Fintype.card σ) := by nlinarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80
