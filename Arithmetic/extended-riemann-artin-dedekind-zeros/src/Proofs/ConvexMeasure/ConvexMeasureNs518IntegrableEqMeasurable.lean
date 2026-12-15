module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs518

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

private theorem integrable_eq_of_measurable_lem_30 {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ μ, 0 ≤ f μ)
    (h1 : ∀ μ, f μ ≤ 1) {Y : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Y) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' hg (hf.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  by_cases h : f μ = 0
  · simp only [h, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
  · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs μ h), Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (h0 μ) hμ0.le), div_eq_mul_inv]
    calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact h1 μ
      _ = μ⁻¹ := one_mul _

private theorem convex_measure_eq_of_integrable_lem (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0)
    (hi1 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) * (a m μ - θ : ℝ≥0) / μ) (Set.Ioi 0))
    (norm_le_lem_352 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) / μ) (Set.Ioi 0)) :
    sumIntegralDef n a (fun m μ => a m μ - θ) =
      sumIntegralDef n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) + θ * IsPrimeSumIntegralNeZeroPred n (fun m μ => a m μ - θ) := by
  unfold sumIntegralDef IsPrimeSumIntegralNeZeroPred
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul, ← integral_add (hi1 m) ((norm_le_lem_352 m).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  rcases le_total θ (a m μ) with h | h
  · simp only [NNReal.coe_sub h]
    ring
  · simp only [tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring

private theorem convex_measure_le_lem_2044 {T N θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hN : N ≤ T ^ (1 / 2000 : ℝ))
    (h_ne_zero_hyp_2022 : 0 ≤ θ) (hθ : θ ≤ 1) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) + 10 * T ^ (-((1 / 3 : ℝ) ^ 1)) * N + θ * (1 / T) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  set s := T ^ (-(1 / 3 : ℝ) + 1 / 2000) with hs
  have hs0 : 0 ≤ s := by positivity
  have he1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ s := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have he0 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by positivity
  have heN : T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ s := by
    have hN' : N ≤ T ^ (1 / 2000 : ℝ) := hN
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hN' he0
      _ = s := by rw [hs, ← Real.rpow_add val_fld_2864]; norm_num
  have hinv : 1 / T ≤ s := by
    rw [hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_27948 : θ * (1 / T) ≤ s := by
    have : 0 ≤ 1 / T := by positivity
    nlinarith
  have h12 : (12 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : (12 : ℝ) ^ (100 : ℝ) ≤ T := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ hT
      calc (12 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (200 : ℕ) := by norm_num
        _ ≤ (10 : ℝ) ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (12 : ℝ) = ((12 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one]
      _ ≤ T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hfin : T ^ (1 / 100 : ℝ) * s ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    rw [hs, ← Real.rpow_add val_fld_2864]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  nlinarith

theorem convex_measure_prop_of_log_lem_28 (hT : IsTendstoEqPred20 sc) {θ : ℝ≥0} (hθ : θ ≤ 1) {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (h_step_hyp_578 : w.ConvexMeasureNs1206 sc Q a) (h_step_hyp_7182 : w.ConvexMeasureNs1206 sc Q fun m μ => a m μ - θ) (h_step_hyp_55626 : w.ConvexMeasureNs1206 sc Q₂ a)
    {ζ : ZmodLogZmodStruct w sc q a} {h_step_hyp_50368 : ZmodLogZmodStruct w sc q fun m μ => a m μ - θ} (hζ : AbsZmodStruct2 ζ) (h_step_hyp_28466 : AbsZmodStruct2 h_step_hyp_50368)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    sumIntegralDef sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) - tendstoDef sc 2 ≤
      tensorLiouvilleDef_126 ((card_prop_lem_8 θ ζ.toConvexMeasureNs1988).Y X) (h_step_hyp_50368.Y X) := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  set CoreArithmeticNs1070 : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_step_hyp_50332
  have h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070 := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_14288 : CoreArithmeticNs1070 ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_hyp_50332, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_step_hyp_9926 : ∀ {c : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc Q c), sumIntegralDef sc.n c c ≤ CoreArithmeticNs1070 ^ 2 := by
    intro c J
    have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.combinatorics_graph_le_lem_1604⟩
    rw [h_step_hyp_14288]
    exact (log_le_of_measurable_lem_4 J.convex_measure_eq_lem_2594.1 J.le_one h_le_hyp_11368 hs).trans hT.2.1
  have hga := h_step_hyp_9926 h_step_hyp_578
  have hgr := h_step_hyp_9926 h_step_hyp_7182
  have hle : Le (zmodZmodDef_162 Q q) h_step_hyp_578.toArtinGaloisNs814.toConvexMeasureNs1988 ζ.toConvexMeasureNs1988 (tendstoDef sc 1) :=
    convex_measure_prop_of_log_lem_58 (fun m μ => le_refl (a m μ)) h_step_hyp_578 h_step_hyp_578 hQ₂ h_log_le_hyp_482 h_step_hyp_55626 hζ hQ h_step_hyp_55370 hT
  have hy : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (ζ.toConvexMeasureNs1988.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X' hX'
    have h1 := (abs_le.mp (hζ.finrank_abs_zmod_eq_lem X' hX')).2
    have hsq : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
    have h_le_hyp_3418 : CoreArithmeticNs1070 ^ 2 ≤ sc.T - 1 := by
      rw [h_step_hyp_14288]
      have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
        have h : (2 : ℝ) ^ (2 : ℝ) ≤ sc.T := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (le_trans (by norm_num : ((2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
      nlinarith
    have hinv : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
    have hn2 : norm_integral_eq_of_measurable_lem (ζ.toConvexMeasureNs1988.Y X') ^ 2 ≤ (sc.T ^ (1 / 2 : ℝ)) ^ 2 := by
      show norm_integral_eq_of_measurable_lem (ζ.Y X') ^ 2 ≤ _
      rw [hsq]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hn2
  have hip := convex_measure_prop_of_zmod_lem_196 hT h_le_hyp_4398 h_le_hyp_10760 hga hgr (id : ZMod q → ZMod q)
    (by simpa using PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.refl (ZMod q))) h_step_hyp_578 ζ.toConvexMeasureNs1988 hy hle hQ h_step_hyp_55370 h_step_hyp_7182 h_step_hyp_28466 hX
  obtain ⟨E, -, h_step_hyp_42726⟩ := sum_eq_zero_of_submodule_card_lem Unit hX.1
  obtain ⟨B, hB, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hX h_step_hyp_42726.symm
  have hfix : ConvexMeasureConeNs2 X (ζ.Y X) := ζ.fix X hX
  have hfr : ConvexMeasureConeNs2 X (h_step_hyp_50368.Y X) := h_step_hyp_50368.fix X hX
  have h_eq_hyp_4572 : (card_prop_lem_8 θ ζ.toConvexMeasureNs1988).Y X = absDef_484 X (ζ.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := abs_le_lem_1736 hB hfix θ
  have h_step_hyp_27034 := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 X).1 (closed_abs_eq_lem_2 X).2 (ζ.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)).2.2.1
    (h_step_hyp_50368.Y X) hfr
  have prod_prop_lem := convex_measure_le_lem_3684 (h_step_hyp_50368.Y X) (ζ.Y X) (θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : tensorLiouvilleDef_126 (h_step_hyp_50368.Y X) (θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = θ * tensorLiouvilleDef_126 (h_step_hyp_50368.Y X) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    have h := convex_measure_le_lem_1476 1 θ (h_step_hyp_50368.Y X) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
    rw [one_smul, NNReal.coe_one, one_mul] at h
    exact h
  have h_mem_hyp_1824 : B.ArtinGaloisNs2186 (h_step_hyp_50368.Y X) := hfr.on hB.ge
  have h_witt_le_hyp := ((WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := w.A.toConvexMeasureNs210) B).polynomial_rings_iff_lem_330 _).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 h_mem_hyp_1824)
  rw [hB.top] at h_witt_le_hyp
  have h_step_hyp_12346 := (abs_le.mp (h_step_hyp_28466.zmod_fld_8 X hX)).2
  have hs : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(h_step_hyp_7182.supp m μ (by exact_mod_cast h)).1, lt_of_lt_of_le (h_step_hyp_7182.supp m μ (by exact_mod_cast h)).2 sc.combinatorics_graph_le_lem_1604⟩
  have hmeas : ∀ m, Measurable fun μ => ((a m μ - θ : ℝ≥0) : ℝ) := fun m =>
    measurable_coe_nnreal_real.comp (h_step_hyp_7182.convex_measure_eq_lem_2594.1 m)
  have h_val_hyp_138 : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≤ 1 := fun m μ => by exact_mod_cast h_step_hyp_7182.le_one m μ
  have coreArithmeticDef_2274 := convex_measure_eq_of_integrable_lem sc.n a θ
    (fun m => integrable_eq_of_measurable_lem_30 ((hmeas m).mul (hmeas m)) (fun μ => by positivity)
      (fun μ => by nlinarith [h_val_hyp_138 m μ, NNReal.coe_nonneg (a m μ - θ)])
      (fun μ h => hs m μ (by rintro h'; exact h (by rw [h', zero_mul]))))
    (fun m => integrable_eq_of_measurable_lem_30 (hmeas m) (fun μ => by positivity) (h_val_hyp_138 m) (hs m))
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  have h_step_hyp_47216 := convex_measure_le_lem_2044 hT.1 (le_refl CoreArithmeticNs1070) h_ne_zero_hyp_2022 h_le_hyp_10488
  have h_le_hyp_4012 : (θ : ℝ) * tensorLiouvilleDef_126 (h_step_hyp_50368.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤
      θ * IsPrimeSumIntegralNeZeroPred sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_2022
  have h_le_hyp_12946 : (θ : ℝ) * tensorLiouvilleDef_126 (h_step_hyp_50368.Y X) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) =
      -((θ : ℝ) * tensorLiouvilleDef_126 (h_step_hyp_50368.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X)) := by
    linear_combination (θ : ℝ) * h_witt_le_hyp
  have h_step_hyp_12340 : tensorLiouvilleDef_126 (ζ.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (h_step_hyp_50368.Y X) ≤
      tensorLiouvilleDef_126 (absDef_484 X (ζ.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)) (h_step_hyp_50368.Y X) := h_step_hyp_27034
  have h_eq_hyp_7928 : sumIntegralDef sc.n a (fun m μ => a m μ - θ) - tendstoDef sc 1 - 10 * tendstoDef sc 1 * CoreArithmeticNs1070 ≤
      tensorLiouvilleDef_126 (ζ.Y X) (h_step_hyp_50368.Y X) := hip
  rw [h_eq_hyp_4572]
  have hc1 : tensorLiouvilleDef_126 (h_step_hyp_50368.Y X) (ζ.Y X) = tensorLiouvilleDef_126 (ζ.Y X) (h_step_hyp_50368.Y X) := convex_measure_eq_lem_500 _ _
  have norm_le_lem_26 := convex_measure_eq_lem_500 (ζ.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (h_step_hyp_50368.Y X)
  unfold tendstoDef at h_eq_hyp_7928 ⊢
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs518
