module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart2
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs518ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs518IntegrableEqMeasurable
public import Proofs.ConvexMeasure.ConvexMeasureNs518ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_le_of_abs_lem_20 {T g v s p : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hg : g ≤ T ^ (1 / 1000 : ℝ))
    (hs : |s ^ 2 - g| ≤ 1 / T) (abs_sum_le_lem_246 : 0 ≤ v)
    (core_arithmetic_eq_lem_15176 : v ≤ √g + √(2 / T + (T ^ (-((1 / 3 : ℝ) ^ 2))) ^ 2 / 50) + T ^ (-(1 / 20 : ℝ)))
    (hp : g - T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ p) :
    v ^ 2 + s ^ 2 - 2 * p ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
  have h_le_hyp_10212 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have h_eq_hyp_1574 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_le_hyp_10212 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear h_le_hyp_10212
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 2000 : ℝ) with hP
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow val_fld_5822 (by norm_num)
  have he0 : 0 ≤ e := by positivity
  have het : e ≤ t := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have hinv : 1 / T ≤ t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_ne_hyp_304 : t ^ 2 ≤ t := by nlinarith
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : √(2 / T + e ^ 2 / 50) ≤ 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : 2 / T = 2 * (1 / T) := by ring
    have matrix_linear_eq_lem_6442 : e ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ he0 het 2
    nlinarith
  have hsg : √g ≤ P := by
    refine (Real.sqrt_le_sqrt hg).trans (le_of_eq ?_)
    rw [hP, Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have habs := abs_le.mp hs
  have h_step_hyp_53286 : 0 < 1 / T := one_div_pos.mpr val_fld_2864
  have hgg : √g ^ 2 ≤ g + 1 / T := by
    by_cases matrixLinearDef_936 : 0 ≤ g
    · rw [Real.sq_sqrt matrixLinearDef_936]
      linarith
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      nlinarith [sq_nonneg s]
  have hv' : v ≤ √g + 3 * t := by linarith
  have h1 : v ^ 2 ≤ √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by
    calc v ^ 2 ≤ (√g + 3 * t) ^ 2 := pow_le_pow_left₀ abs_sum_le_lem_246 hv' 2
      _ = √g ^ 2 + 6 * (√g * t) + 9 * t ^ 2 := by ring
  have h2 : √g * t ≤ P * t := mul_le_mul_of_nonneg_right hsg matrix_linear_exists_lem_1318
  have h3 : t ≤ P * t := le_mul_of_one_le_left matrix_linear_exists_lem_1318 hP1
  have hsum : v ^ 2 + s ^ 2 - 2 * p ≤ 19 * (P * t) := by linarith
  have h_step_hyp_29500 : 0 ≤ P * t := by positivity
  have hfin : T ^ (1 / 100 : ℝ) * (P * t) ≤ (T ^ (-((1 / 3 : ℝ) ^ 4))) ^ 2 := by
    rw [hP, ht, ← Real.rpow_add val_fld_2864, ← Real.rpow_add val_fld_2864, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  nlinarith

theorem log_exists_lem_70 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, IsTendstoEqPred20 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q a) → Nonempty (w.ConvexMeasureNs1206 sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : ZmodLogZmodStruct w sc q' (fun m μ => min (a m μ) θ), AbsZmodStruct2 ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q₂ a) → Nonempty (w.ConvexMeasureNs1206 sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ h_step_hyp_2982 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), AbsZmodStruct2 h_step_hyp_2982) →
    ∀ {ζ : ZmodLogZmodStruct w sc q a} {h_step_hyp_9794 : ZmodLogZmodStruct w sc q fun m μ => min (a m μ) θ}
      {h_step_hyp_50368 : ZmodLogZmodStruct w sc q fun m μ => a m μ - θ}, AbsZmodStruct2 ζ → AbsZmodStruct2 h_step_hyp_9794 → AbsZmodStruct2 h_step_hyp_50368 →
    MatrixLinearExpansionNs (card_prop_lem_8 θ ζ.toConvexMeasureNs1988) h_step_hyp_50368.toConvexMeasureNs1988 (tendstoDef sc 4) := by
  obtain ⟨c, hc⟩ := ConvexMeasureNs518.log_exists_lem_52
  refine ⟨c, ?_⟩
  rintro w sc q q' Q _ _ _ a θ hT hθ hdvd hq' hQ h_step_hyp_55370 ⟨CoreArithmeticNs896⟩ ⟨IsAnalyticDetDerivLePred⟩ ⟨h_step_hyp_16160⟩ hζ' Q₂ _ hQ₂ h_log_le_hyp_482 ⟨h_step_hyp_38096⟩ ⟨h_step_hyp_61554⟩ ⟨MatrixLinearNs476⟩
    ⟨h_step_hyp_2982, h_step_hyp_26596⟩ ζ h_step_hyp_9794 h_step_hyp_50368 hζ h_mem_hyp_2364 h_step_hyp_28466
  intro X hX
  have h_step_hyp_47216 := hc (b := fun m μ => min (a m μ) θ) hT hθ (fun m μ => min_le_right _ _) hdvd hq' hQ h_step_hyp_55370 hQ₂
    h_log_le_hyp_482 ⟨IsAnalyticDetDerivLePred⟩ ⟨h_step_hyp_61554⟩ hζ' h_mem_hyp_2364 X hX
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := ConvexMeasureNs518.convex_measure_prop_of_log_lem_28 hT hθ hQ h_step_hyp_55370 hQ₂ h_log_le_hyp_482 CoreArithmeticNs896 h_step_hyp_16160 h_step_hyp_38096 hζ h_step_hyp_28466 hX
  have h_step_hyp_47996 : MatrixLinearExpansionNs ζ.toConvexMeasureNs1988 h_step_hyp_9794.toConvexMeasureNs1988
      (√(zmodDef_336 sc.n a fun m μ => min (a m μ) θ) + √(2 / sc.T + tendstoDef sc 2 ^ 2 / 50)) :=
    fun Y hY => convex_measure_le_of_log_zmod_lem_12 hQ h_step_hyp_55370 hT CoreArithmeticNs896 IsAnalyticDetDerivLePred MatrixLinearNs476 h_step_hyp_26596 hζ h_mem_hyp_2364 hY
  rw [ConvexMeasureNs518.convex_measure_eq_lem_6192 CoreArithmeticNs896 θ] at h_step_hyp_47996
  have h_eq_hyp_4572 := MatrixLinearExpansionNs.card_prop_lem_8 θ h_step_hyp_47996 X hX
  have core_arithmetic_eq_lem_15176 : norm_integral_eq_of_measurable_lem ((card_prop_lem_8 θ ζ.toConvexMeasureNs1988).Y X) ≤ √(sumIntegralDef sc.n (fun m μ => a m μ - θ) fun m μ => a m μ - θ) +
      √(2 / sc.T + tendstoDef sc 2 ^ 2 / 50) + sc.T ^ (-(1 / 20 : ℝ)) := by
    have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem ((card_prop_lem_8 θ ζ.toConvexMeasureNs1988).Y X) ≤ dist ((card_prop_lem_8 θ ζ.toConvexMeasureNs1988).Y X) ((card_prop_lem_8 θ h_step_hyp_9794.toConvexMeasureNs1988).Y X) +
        norm_integral_eq_of_measurable_lem ((card_prop_lem_8 θ h_step_hyp_9794.toConvexMeasureNs1988).Y X) := dist_triangle _ _ _
    linarith
  have hg : sumIntegralDef sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
    have hs : ∀ m μ, (fun m μ => a m μ - θ) m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(h_step_hyp_16160.supp m μ h).1, lt_of_lt_of_le (h_step_hyp_16160.supp m μ h).2 sc.combinatorics_graph_le_lem_1604⟩
    exact (log_le_of_measurable_lem_4 h_step_hyp_16160.convex_measure_eq_lem_2594.1 h_step_hyp_16160.le_one h_le_hyp_11368 hs).trans hT.2.1
  have hsq := convex_measure_le_of_abs_lem_20 hT.1 hg (h_step_hyp_28466.finrank_abs_zmod_eq_lem X hX) (convex_measure_eq_zero_lem_728 _) core_arithmetic_eq_lem_15176 polynomial_rings_le_of_mvpoly_poly_lem_152
  have hd : dist ((card_prop_lem_8 θ ζ.toConvexMeasureNs1988).Y X) (h_step_hyp_50368.Y X) ^ 2 ≤ tendstoDef sc 4 ^ 2 := by
    rw [abs_le_lem_16]
    exact hsq
  have core_arithmetic_exists_lem_828 := dist_nonneg (x := (card_prop_lem_8 θ ζ.toConvexMeasureNs1988).Y X) (y := h_step_hyp_50368.Y X)
  have he0 : 0 ≤ tendstoDef sc 4 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs1482
