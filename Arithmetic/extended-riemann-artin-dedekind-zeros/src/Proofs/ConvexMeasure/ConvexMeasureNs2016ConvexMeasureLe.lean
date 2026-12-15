module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs2016
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

theorem convex_measure_le_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {n : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : IsSaturated.CoreArithmeticNs2290 p n ϖ f) {r m k : ℕ}
    (artin_galois_eq_lem_782 : m + k = r) :
    primeSumPrimeDef p n (IsSaturated.CoreArithmeticNs1482 r m k f) (IsSaturated.CoreArithmeticNs1482 r m k f) ≤ ((r : ℝ) + 1) * n * (6 * r) ^ 2 := by
  set s : Set ℝ := Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) with hs
  have hms : MeasurableSet s := measurableSet_Icc
  have hM : PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p s ≤ ENNReal.ofReal (1 / 3) := by
    unfold PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38
    rw [withDensity_apply _ hms]
    calc ∫⁻ x in s, ENNReal.ofReal x⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p))
        ≤ ∫⁻ _x in s, ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p)) := by
          apply setLIntegral_mono measurable_const
          intro x hx
          apply ENNReal.ofReal_le_ofReal
          rcases (NNReal.coe_nonneg ϖ).eq_or_lt with h0 | h0
          · have hx0 : x = 0 := by
              rw [hs, ← h0] at hx
              linarith [hx.1, hx.2]
            rw [hx0, ← h0]
            simp
          · exact inv_anti₀ (by positivity) hx.1
      _ = ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ * (volume.restrict (Set.Ico (1 : ℝ) p)) s := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ * volume s := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (1 / 3) := by
          rw [hs, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rcases (NNReal.coe_nonneg ϖ).eq_or_lt with h0 | h0
          · rw [← h0]
            norm_num
          · have e : (3 * (ϖ : ℝ))⁻¹ * (4 * ϖ - 3 * ϖ) = 1 / 3 := by
              field_simp
              ring
            rw [e]
  have hfin : PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p s < ⊤ := lt_of_le_of_lt hM ENNReal.ofReal_lt_top
  have h_eq_hyp_6764 : (PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p s).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (hM.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  have zmodDef_48 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k f i j) μ : ℝ≥0) : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k f i j) μ : ℝ≥0) ≤
        s.indicator (fun _ => (6 * (r : ℝ)) ^ 2) μ := by
    intro i j μ
    have h1 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k f i j) μ ≤ IsSaturated.CoreArithmeticNs1482 r m k f i j μ := Set.indicator_le_self _ _ μ
    have h0 : (0 : ℝ) ≤ (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k f i j) μ : ℝ≥0) := NNReal.coe_nonneg _
    by_cases hμ : μ ∈ s
    · rw [Set.indicator_of_mem hμ]
      have h2 : IsSaturated.CoreArithmeticNs1482 r m k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
        simp only [IsSaturated.CoreArithmeticNs1482]
        split_ifs
        · exact Nat.cast_le.mpr (by omega)
        · exact zero_le
      have h3 : ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k f i j) μ : ℝ≥0) : ℝ) ≤ 6 * r := by
        have h4 := h1.trans h2
        exact_mod_cast h4
      nlinarith
    · rw [Set.indicator_of_notMem hμ]
      have h2 : IsSaturated.CoreArithmeticNs1482 r m k f i j μ = 0 := by
        simp only [IsSaturated.CoreArithmeticNs1482]
        rw [if_neg]
        intro hij
        exact hμ (by
          by_contra h
          have := hf.prop_fld_1660 μ h
          omega)
      have h5 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k f i j) μ = 0 := le_antisymm (h2 ▸ h1) zero_le
      rw [h5]
      simp
  have h_le_hyp_9302 : ∀ (i : Fin (m + 1)) (j : ℕ),
      PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k f i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k f i j)) ≤ (6 * (r : ℝ)) ^ 2 := by
    intro i j
    unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef
    have hint : Integrable (s.indicator fun _ => (6 * (r : ℝ)) ^ 2) (PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p) :=
      IntegrableOn.integrable_indicator (by
        haveI : IsFiniteMeasure ((PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p).restrict s) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
        exact integrable_const _) hms
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) hint
      (Filter.Eventually.of_forall (zmodDef_48 i j))).trans ?_
    rw [integral_indicator_const _ hms, smul_eq_mul]
    have hr : (0 : ℝ) ≤ (6 * (r : ℝ)) ^ 2 := by positivity
    calc (PlacedTensorLiouville.MatrixLinearNs370.zmodDef_38 p).real s * (6 * (r : ℝ)) ^ 2 ≤ 1 * (6 * (r : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right h_eq_hyp_6764 hr
      _ = (6 * (r : ℝ)) ^ 2 := one_mul _
  have hsum : primeSumPrimeDef p n (IsSaturated.CoreArithmeticNs1482 r m k f) (IsSaturated.CoreArithmeticNs1482 r m k f) ≤
      ∑ _i : Fin (m + 1), ∑ _j ∈ Finset.range n, (6 * (r : ℝ)) ^ 2 := by
    unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_le_hyp_9302 i j
  refine hsum.trans ?_
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_le_hyp_10594 : (m : ℝ) ≤ r := by exact_mod_cast (by omega : m ≤ r)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ (n : ℝ) * (6 * r) ^ 2 := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) + 1 ≤ r + 1) core_arithmetic_exists_lem_758]

end ArtinDedekindLSeries.Full.ConvexMeasureNs2016
