module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart9
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart9
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L}


private theorem artin_galois_eq_of_prime_lem_82 {p : ℕ} [Fact p.Prime] (hW : IsConvexMeasureIffPred8) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.matrixMatrixDef_4 p n a b = sumIntegralDef n a b := by
  unfold Cone.matrixMatrixDef_4 sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [convex_measure_eq_lem_5566 hW hlo (ha m), convex_measure_eq_lem_5566 hW hlo (hb m)]
  unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef
  refine integral_eq_of_prime_lem fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

private theorem log_le_of_measurable_lem_4 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : sumIntegralDef n a a ≤ n * Real.log Y := by
  unfold sumIntegralDef
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ Real.log Y := by
    intro m
    have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo (1 : ℝ) Y).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a m μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have polynomial_rings_lt_lem_106 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
              rw [div_eq_mul_inv]
              calc (a m μ : ℝ) * a m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log Y := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo]
          rw [show max (0 : ℝ) 1 = 1 by norm_num, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hY, integral_inv_of_pos one_pos (by linarith), div_one]
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ _m ∈ Finset.range n, Real.log Y := Finset.sum_le_sum fun m _ => key m
    _ = n * Real.log Y := by simp

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) : |norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 - sumIntegralDef sc.n a a| ≤ 100 * sc.e * sc.T := by
  obtain ⟨P, h_step_hyp_36616, hP⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω (J.names X hX) sc.abs_le_lem_196
  obtain ⟨E, hE⟩ := J.zmod_prop_of_prime_lem_20 w hX P h_step_hyp_36616
  have hd := hP E (hE.mono (by linarith [sc.core_arithmetic_lt_lem_244]))
  have h7 := sc.ω.prop_fld_2172 P h_step_hyp_36616
  have hlo : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P h_step_hyp_36616).1
  have hc : norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ^ 2 = sumIntegralDef sc.n a a := by
    rw [← convex_measure_eq_zero_lem_266, w.convex_measure_eq_of_prime_zmod_lem_30 P h7 J.convex_measure_eq_lem_2594 J.convex_measure_eq_lem_2594 hE.1, artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hlo J.supp J.supp]
  have h_le_hyp_11368 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith [(sc.computable_exists_lem_38 P h_step_hyp_36616).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2, (sc.computable_exists_lem_38 P h_step_hyp_36616).1, (sc.computable_exists_lem_38 P h_step_hyp_36616).2]⟩
  have h_eq_hyp_538 : sumIntegralDef sc.n a a ≤ sc.T := (log_le_of_measurable_lem_4 J.convex_measure_eq_lem_2594.1 J.le_one h_le_hyp_11368 hs).trans sc.log_le_fld_60
  have hxc : |norm_integral_eq_of_measurable_lem (J.Y X) - norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a E)| ≤ sc.e := by
    rw [← (w.artin_galois_eq_lem_10470 (J.artin_galois_le_lem_506 h_step_hyp_36616) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans hd
  have h_card_hyp_30 : norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ≤ √sc.T := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    exact Real.sqrt_le_sqrt (hc ▸ h_eq_hyp_538)
  have he1 : sc.e ≤ 1 := sc.abs_le_lem_196.le
  rw [← hc]
  exact abs_le_lem_1834 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) hxc h_card_hyp_30 sc.polynomial_rings_lt_lem_40 he1 sc.artin_galois_le_lem_1846

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a) {X : towerBound → convexMeasureDef_696 w.D q}
    (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem (J.Y X) ≤ 2 * √sc.T := by
  have h := J.abs_le_of_zmod_lem w hX
  obtain ⟨P, h_step_hyp_36616, -⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω (J.names X hX) sc.abs_le_lem_196
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prop_fld_2172 P h_step_hyp_36616
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [(sc.computable_exists_lem_38 P h_step_hyp_36616).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.computable_exists_lem_38 P h_step_hyp_36616).1, (sc.computable_exists_lem_38 P h_step_hyp_36616).2]⟩
  have h_eq_hyp_538 : sumIntegralDef sc.n a a ≤ sc.T := (log_le_of_measurable_lem_4 J.convex_measure_eq_lem_2594.1 J.le_one h_le_hyp_11368 hs).trans sc.log_le_fld_60
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hsq : norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 ≤ (2 * √sc.T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt val_fld_2864.le]
    have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by
      have := mul_le_mul_of_nonneg_right sc.tot_deg_le_lem_36 val_fld_2864.le
      rwa [div_mul_cancel₀ 1 val_fld_2864.ne'] at this
    linarith [le_abs_self (norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 - sumIntegralDef sc.n a a), sc.artin_galois_le_lem_1846]
  exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) (by norm_num)).1 hsq

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_896 {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) (J' : w.ConvexMeasureNs1206 sc β q a') {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (J.Y X) (J'.Y X) - sumIntegralDef sc.n a a'| ≤ 100 * sc.e * sc.T := by
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.zmod_ne_lem_36
  have hT := sc.artin_galois_le_lem_1846
  have hτ := sc.core_arithmetic_lt_lem_244
  have good : ∀ P ∈ sc.ω.S, ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n (sc.τ / 10) E (w.artinGaloisDef_1058 β X) →
      norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ^ 2 = sumIntegralDef sc.n a a ∧
        norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E) ^ 2 = sumIntegralDef sc.n a' a' ∧
        dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E) ^ 2 =
          sumIntegralDef sc.n a a + sumIntegralDef sc.n a' a' - 2 * sumIntegralDef sc.n a a' := by
    intro P hP E hE
    have h7 := sc.ω.prop_fld_2172 P hP
    have hlo : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P hP).1
    have hu := hE.1
    have e1 : norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) ^ 2 = sumIntegralDef sc.n a a := by
      rw [← convex_measure_eq_zero_lem_266, w.convex_measure_eq_of_prime_zmod_lem_30 P h7 J.convex_measure_eq_lem_2594 J.convex_measure_eq_lem_2594 hu, artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hlo J.supp J.supp]
    have e2 : norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E) ^ 2 = sumIntegralDef sc.n a' a' := by
      rw [← convex_measure_eq_zero_lem_266, w.convex_measure_eq_of_prime_zmod_lem_30 P h7 J'.convex_measure_eq_lem_2594 J'.convex_measure_eq_lem_2594 hu, artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hlo J'.supp J'.supp]
    have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E) = sumIntegralDef sc.n a a' := by
      rw [w.convex_measure_eq_of_prime_zmod_lem_30 P h7 J.convex_measure_eq_lem_2594 J'.convex_measure_eq_lem_2594 hu, artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hlo J.supp J'.supp]
    refine ⟨e1, e2, ?_⟩
    rw [abs_le_lem_16, e1, e2, matrix_linear_eq_lem_9940]
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (J.names X hX) (J'.names X hX)
  obtain ⟨P0, hP0, val_fld_4070⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω hM (by linarith)
  obtain ⟨PolynomialRingsNs1206, h_step_hyp_4904⟩ := J.zmod_prop_of_prime_lem_20 w hX P0 hP0
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := good P0 hP0 PolynomialRingsNs1206 h_step_hyp_4904
  have hQ : sc.ω.ConvexMeasureNs2124 (sc.e + sc.e) fun P => dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (J'.Y X)) ≤
      dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) + 2 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.zmod_prop_of_prime_lem_20 w hX P hP
    obtain ⟨-, -, linear_recurrence_eq_lem_228⟩ := good P hP E hE
    have h_eq_hyp_7458 : dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E) =
        dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) := by
      rw [← Real.sqrt_sq dist_nonneg, linear_recurrence_eq_lem_228, ← coreArithmeticDef_2204, Real.sqrt_sq dist_nonneg]
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E (hE.mono (by linarith))
    have t1 := dist_triangle_right (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (J'.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E)
    have t2 := dist_triangle (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E)
    calc dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (J'.Y X))
        ≤ dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E) + dist (w.zmodZmodDef P (J'.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E) := t1
      _ ≤ (dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) +
            dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E)) +
            dist (w.zmodZmodDef P (J'.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a' E) := add_le_add_left t2 _
      _ ≤ (sc.e + dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206)) + sc.e :=
          add_le_add (add_le_add d1 h_eq_hyp_7458.le) d2
      _ = dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) + 2 * sc.e := by ring
  have mvpoly_poly_ideal_exists_lem_42 := w.convex_measure_le_lem_3322 sc (J.approx X hX) (J'.approx X hX) J.artin_galois_le_lem_506 hc (by linarith) hQ
  have d1 := val_fld_4070.1 PolynomialRingsNs1206 (h_step_hyp_4904.mono (by linarith))
  have d2 := val_fld_4070.2 PolynomialRingsNs1206 (h_step_hyp_4904.mono (by linarith))
  have h_step_hyp_26672 := w.artin_galois_le_of_prime_lem_32 P0 (J.Y X) (J'.Y X)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) - 2 * sc.e ≤ dist (J.Y X) (J'.Y X) := by
    have matrix_linear_le_lem_2088 : dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) ≤
        dist (w.zmodZmodDef P0 (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) + dist (w.zmodZmodDef P0 (J.Y X)) (w.zmodZmodDef P0 (J'.Y X)) +
          dist (w.zmodZmodDef P0 (J'.Y X)) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) := by
      have := dist_triangle4 (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.zmodZmodDef P0 (J.Y X)) (w.zmodZmodDef P0 (J'.Y X))
        (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206)
      rwa [dist_comm (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.zmodZmodDef P0 (J.Y X))] at this
    linarith
  have hx : |norm_integral_eq_of_measurable_lem (J.Y X) - norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206)| ≤ sc.e := by
    rw [← (w.artin_galois_eq_lem_10470 (J.artin_galois_le_lem_506 hP0) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d1
  have hy : |norm_integral_eq_of_measurable_lem (J'.Y X) - norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206)| ≤ sc.e := by
    rw [← (w.artin_galois_eq_lem_10470 (J.artin_galois_le_lem_506 hP0) (J'.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d2
  have h7 : (7 : ℝ) ≤ P0 := by exact_mod_cast sc.ω.prop_fld_2172 P0 hP0
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [(sc.computable_exists_lem_38 P0 hP0).2]
  have h_eq_hyp_538 : ∀ {b : ℕ → ℝ → ℝ≥0}, w.ConvexMeasureNs1206 sc β q b → sumIntegralDef sc.n b b ≤ sc.T := fun {b} K =>
    (log_le_of_measurable_lem_4 K.convex_measure_eq_lem_2594.1 K.le_one h_le_hyp_11368 fun m μ h' =>
      ⟨(K.supp m μ h').1, by linarith [(K.supp m μ h').2, (sc.computable_exists_lem_38 P0 hP0).1, (sc.computable_exists_lem_38 P0 hP0).2]⟩).trans
      sc.log_le_fld_60
  have h_ne_zero_hyp_1336 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_sum_hyp_338 : √sc.T ≤ sc.T / 10 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ sc.T by linarith)]
  have hcs : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ sc.T → c ≤ √sc.T := fun {c} hc h => by
    rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h
  have hcx := hcs (convex_measure_eq_zero_lem_728 _) (g1 ▸ h_eq_hyp_538 J)
  have h_mem_hyp_4048 := hcs (convex_measure_eq_zero_lem_728 _) (g2 ▸ h_eq_hyp_538 J')
  have hD : dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) ≤ 2 * √sc.T := by
    have := dist_triangle (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) 0 (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206)
    rw [dist_comm 0] at this
    exact this.trans (by unfold norm_integral_eq_of_measurable_lem at hcx h_mem_hyp_4048; linarith)
  have hd : |dist (J.Y X) (J'.Y X) - dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206)| ≤ 15 * sc.e :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have artin_galois_eq_lem_2998 := abs_le_lem_1356 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) hx hcx (by linarith)
  have coreArithmeticDef_1234 := abs_le_lem_1356 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) hy h_mem_hyp_4048 (by linarith)
  have IsMvpolyPolyCardExistsPred10 := abs_le_lem_1356 dist_nonneg dist_nonneg hd hD (by linarith)
  have hip : tensorLiouvilleDef_126 (J.Y X) (J'.Y X) = (norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 + norm_integral_eq_of_measurable_lem (J'.Y X) ^ 2 - dist (J.Y X) (J'.Y X) ^ 2) / 2 := rfl
  have h_le_hyp_2466 : sumIntegralDef sc.n a a' = (norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) ^ 2 + norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) ^ 2 -
      dist (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a PolynomialRingsNs1206) (w.combinatoricsGraphDef_32.cone_2 P0 sc.n a' PolynomialRingsNs1206) ^ 2) / 2 := by rw [g1, g2, coreArithmeticDef_2204]; ring
  rw [hip, h_le_hyp_2466]
  have core_arithmetic_eq_lem_4516 : sc.e * √sc.T ≤ sc.e * (sc.T / 10) := mul_le_mul_of_nonneg_left h_sum_hyp_338 he.le
  have h_ideal_eq_hyp_18 : 100 * sc.e ≤ sc.e * sc.T := by nlinarith
  rw [abs_le] at artin_galois_eq_lem_2998 coreArithmeticDef_1234 IsMvpolyPolyCardExistsPred10 ⊢
  constructor <;> linarith [artin_galois_eq_lem_2998.1, artin_galois_eq_lem_2998.2, coreArithmeticDef_1234.1, coreArithmeticDef_1234.2, IsMvpolyPolyCardExistsPred10.1, IsMvpolyPolyCardExistsPred10.2]

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_118 {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc β q a)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) (J' : w.ConvexMeasureNs1206 sc β q' a) {X : towerBound → convexMeasureDef_696 w.D q} {X' : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X)
    (hX' : MatrixLinearNs1134 X') (h : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 β X o ≠ w.artinGaloisDef_1058 β X' o) ≤ sc.τ / 2) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  have hτ := sc.core_arithmetic_lt_lem_244
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.ConvexMeasureNs2124 (sc.e + sc.e) fun P => dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (J'.Y X')) ≤ 2 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.zmod_prop_of_prime_lem_20 w hX P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E ((hE.convex_measure_prop_of_zmod_lem_18 h).mono (by linarith))
    calc dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (J'.Y X'))
        ≤ dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) + dist (w.zmodZmodDef P (J'.Y X')) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) :=
          dist_triangle_right _ _ _
      _ ≤ sc.e + sc.e := add_le_add d1 d2
      _ = 2 * sc.e := by ring
  have := w.convex_measure_le_lem_3322 sc (J.approx X hX) (J'.approx X' hX') J.artin_galois_le_lem_506 hc
    (by linarith [sc.zmod_ne_lem_36]) hQ
  linarith [sc.polynomial_rings_lt_lem_40]

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) (hc : w.artinGaloisDef_1328 ≤ sc.T) (J' : w.ConvexMeasureNs1206 sc β q' a) {X : towerBound → convexMeasureDef_696 w.D q}
    {X' : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') {τ₀ : ℝ} (h_step_hyp_15398 : τ₀ ≤ 1 / 4)
    (h : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 β X o ≠ w.artinGaloisDef_1058 β X' o) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ := sc.core_arithmetic_lt_lem_244
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.zmod_ne_lem_36
  have hT := sc.artin_galois_le_lem_1846
  have h_le_hyp_2510 : 0 ≤ τ₀ := le_trans (by unfold card_abs_prod_le_lem; exact measureReal_nonneg) h
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : towerBound → ZMod ((P : ℕ) ^ sc.n), w.ConvexMeasureNs1418 P sc.n (sc.τ / 10) E (w.artinGaloisDef_1058 β X) →
      w.ConvexMeasureNs1418 P sc.n (sc.τ / 10) E' (w.artinGaloisDef_1058 β X') →
        dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E') ≤ 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    intro P hP E E' hE h_exp_le_hyp_114
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_le_hyp_10786 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.computable_exists_lem_38 P hP).2) (Nat.cast_nonneg _)).trans sc.log_le_fld_60
    have hpr : card_abs_prod_le_lem (fun o => E o ≠ E' o) ≤ sc.τ / 10 + τ₀ + sc.τ / 10 := CombinatoricsGraphNs232.ConvexMeasureNs1418.convex_measure_eq_zero_lem_774 (hE.convex_measure_prop_of_zmod_lem_18 h) h_exp_le_hyp_114
    by_cases hx : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
    · have := w.combinatoricsGraphDef_32.convex_measure_le_of_log_prime_lem P J.convex_measure_eq_lem_2594 J.le_one hE.1 h_exp_le_hyp_114.1 (hpr.trans (by linarith)) hx h_le_hyp_10786
      linarith
    · have hd := w.combinatoricsGraphDef_32.convex_measure_le_of_log_prime_lem P J.convex_measure_eq_lem_2594 J.le_one hE.1 h_exp_le_hyp_114.1 (τ₀ := 1 / 2)
        (hpr.trans (by linarith)) le_rfl h_le_hyp_10786
      have h_le_hyp_1738 : coreArithmeticDef_620 (1 / 2) sc.T ≤ √sc.T := by
        unfold coreArithmeticDef_620
        refine Real.sqrt_le_sqrt ?_
        have := Real.binEntropy_le_log_two (p := 1 / 2)
        linarith [Real.log_two_lt_d9]
      have h_le_hyp_6742 : √sc.T ≤ 5 * √(sc.T / 2) := by
        have h1 : √sc.T ≤ √(25 * (sc.T / 2)) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_mul (by norm_num), show √(25 : ℝ) = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have polynomial_rings_le_of_mvpoly_poly_lem_152 : √(sc.T / 2) ≤ coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
        unfold coreArithmeticDef_620
        refine Real.sqrt_le_sqrt ?_
        have hb := Real.binEntropy_nonneg (p := 2 * τ₀ + 2 * sc.τ) (by linarith) (by linarith)
        nlinarith
      linarith
  have hM := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.ConvexMeasureNs2124 (sc.e + sc.e) fun P => dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (J'.Y X')) ≤
      2 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.zmod_prop_of_prime_lem_20 w hX P hP
    obtain ⟨E', h_exp_le_hyp_114⟩ := J'.zmod_prop_of_prime_lem_20 w hX' P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E' (h_exp_le_hyp_114.mono (by linarith))
    have t1 := dist_triangle_right (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (J'.Y X')) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E')
    have t2 := dist_triangle (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E')
    calc dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (J'.Y X'))
        ≤ dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E') + dist (w.zmodZmodDef P (J'.Y X')) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E') := t1
      _ ≤ (dist (w.zmodZmodDef P (J.Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) +
            dist (w.combinatoricsGraphDef_32.cone_2 P sc.n a E) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E')) +
            dist (w.zmodZmodDef P (J'.Y X')) (w.combinatoricsGraphDef_32.cone_2 P sc.n a E') := add_le_add_left t2 _
      _ ≤ (sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T) + sc.e :=
          add_le_add (add_le_add d1 (hcone P hP E E' hE h_exp_le_hyp_114)) d2
      _ = 2 * sc.e + 20 * coreArithmeticDef_620 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have := w.convex_measure_le_lem_3322 sc (J.approx X hX) (J'.approx X' hX') J.artin_galois_le_lem_506 hc (by linarith) hQ
  linarith

end AnalyticZeroFree.Field.Quantitative
