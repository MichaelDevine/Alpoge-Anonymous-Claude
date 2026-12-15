module

public import Proofs.ConvexMeasure.ConvexMeasureNs316ArtinGaloisPred116
public import Proofs.ConvexMeasure.ConeConvexMeasureLePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart4

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs316

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.MatrixLinearNs760 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs198

theorem integral_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p)
    {g : ℝ → ℝ} (hg : ∀ μ, μ ∉ U → g μ = 0) : ∫ μ, g μ ∂zmodDef_38 p = ∫ μ in U, g μ / μ := by
  have hIoo : ∀ μ ∈ U, 1 < μ ∧ μ < p := fun μ hμ => AnalyticZeroFree.Cone.convex_measure_le_lem_700 hW (h_subset_hyp_90 hμ)
  rw [AnalyticZeroFree.integral_eq_of_prime_lem (fun μ hμ => hIoo μ (by by_contra h; exact hμ (hg μ h)))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ hμ => show (0 : ℝ) < μ by linarith [(hIoo μ hμ).1]) (fun μ hμ => ?_)
  rw [hg μ hμ.2, zero_div]

theorem integral_eq_of_measurable_prime_lem_10 {p : ℕ} [Fact p.Prime] (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p) (f : ℝ → ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (U.indicator 1)) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold primeIntegralPrimeDef
  rw [integral_eq_of_prime_lem_14 hW h_subset_hyp_90 (g := fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (U.indicator 1) μ)
    (fun μ hμ => by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, h_subset_hyp_90 hμ]

theorem integral_eq_of_measurable_prime_lem_4 {p : ℕ} [Fact p.Prime] (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p) (f : ℝ → ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (U.indicator 1)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold primeIntegralPrimeDef
  rw [integral_eq_of_prime_lem_14 hW h_subset_hyp_90 (g := fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (U.indicator 1) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ)
    (fun μ hμ => by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, h_subset_hyp_90 hμ]

theorem integral_eq_of_measurable_prime_lem_6 {p : ℕ} [Fact p.Prime] (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p) : primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (U.indicator 1)) = ∫ μ in U, 1 / μ := by
  unfold primeIntegralPrimeDef_2
  rw [integral_eq_of_prime_lem_14 hW h_subset_hyp_90 (g := fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (U.indicator 1) μ : ℝ))
    (fun μ hμ => by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, h_subset_hyp_90 hμ]

theorem sum_lt_lem_16 {m n : ℕ} (h : m ≤ n) (c : ℝ) :
    ∑ j ∈ Finset.range n, (if j < m then c else 0) = m * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem sum_mem_lem_1796 (r : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range (r + 1), (a + b * i + c * (i : ℝ) ^ 2) =
      a * (r + 1) + b * (r * (r + 1) / 2) + c * (r * (r + 1) * (2 * r + 1) / 6) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem convex_measure_eq_lem_2910 (r : ℕ) : (ArtinGaloisNs2082 r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
  have e1 : (r + 1) * r = (r + 1).choose 2 * 2 := by
    have := Nat.add_one_mul_choose_eq r 1
    rwa [Nat.choose_one_right] at this
  have e2 : (r + 2) * (r + 1).choose 2 = (r + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (r + 1) 2
  have h_step_hyp_50370 : ((r : ℝ) + 1) * r = ((r + 1).choose 2 : ℝ) * 2 := by exact_mod_cast e1
  have h_finrank_eq_hyp_16 : ((r : ℝ) + 2) * ((r + 1).choose 2 : ℝ) = ((r + 2).choose 3 : ℝ) * 3 := by exact_mod_cast e2
  have norm_le_lem_26 : ((r + 1).choose 2 : ℝ) = ((r : ℝ) + 1) * r / 2 := by linarith
  rw [norm_le_lem_26] at h_finrank_eq_hyp_16
  unfold ArtinGaloisNs2082
  linarith

theorem integral_eq_of_measurable_prime_lem_8 {p : ℕ} [Fact p.Prime] (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p) {r n m k : ℕ} (hm : m ≤ r) (hmn : m ≤ n) (γ : ℝ → ℝ≥0) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (k • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 r γ) (AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem m U) =
      m * (k * ∫ μ in U, (γ μ : ℝ) / μ) := by
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4
  rw [← sum_lt_lem_16 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · have h_le_hyp_10940 : j < r := lt_of_lt_of_le hj hm
    rw [if_pos hj]
    simp only [AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, if_pos hj, Pi.smul_apply, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, if_pos h_le_hyp_10940]
    rw [integral_eq_of_measurable_prime_lem_10 hW hU h_subset_hyp_90, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    simp [nsmul_eq_mul, mul_div_assoc]
  · rw [if_neg hj]
    simp [AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, if_neg hj, primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2]

theorem integral_eq_of_measurable_prime_lem {p : ℕ} [Fact p.Prime] (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p) {n m : ℕ} (hmn : m ≤ n) :
    AnalyticZeroFree.Cone.mass_2 p n (AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem m U) = m * ∫ μ in U, 1 / μ := by
  unfold AnalyticZeroFree.Cone.mass_2
  rw [← sum_lt_lem_16 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, if_pos hj]
    exact integral_eq_of_measurable_prime_lem_6 hW hU h_subset_hyp_90
  · rw [if_neg hj]
    simp [AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, if_neg hj, primeIntegralPrimeDef_2, AnalyticZeroFree.core_arithmetic_prop_lem_2]

theorem sum_integral_mem_of_measurable_prime_lem {p : ℕ} [Fact p.Prime] (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p) {n m : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem m U j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal) =
      m * ∫ μ in U, μ / μ := by
  rw [← sum_lt_lem_16 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, if_pos hj]
    rw [integral_eq_of_measurable_prime_lem_4 hW hU h_subset_hyp_90]
    refine setIntegral_congr_fun hU (fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := by linarith [(AnalyticZeroFree.Cone.convex_measure_le_lem_700 hW (h_subset_hyp_90 hμ)).1]
    simp only [Real.coe_toNNReal _ hμ0.le]
  · rw [if_neg hj]
    simp [AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem, if_neg hj, primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2]

theorem convex_measure_le_lem_2324 {U : Set ℝ} {m m' j j' : ℕ} (h : j < m → j' < m') (μ : ℝ) :
    AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem m U j μ ≤ AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem m' U j' μ := by
  unfold AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem
  by_cases h1 : j < m
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]
    exact zero_le

theorem integral_eq_of_measurable_prime_lem_2 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_hyp_90 : U ⊆ matrix_linear_eq_lem_80 p) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) :
    primeSumPrimeDef p n (convexMeasureDef_56 r r γ) (convexMeasureDef_828 r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + ArtinGaloisNs2082 r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      primePrimeDef_12 p n (convexMeasureDef_56 r r γ) (convexMeasureDef_828 r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - ArtinGaloisNs2082 r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      sumPrimeDef_10 p n (convexMeasureDef_828 r U) = (ArtinGaloisNs2082 r : ℝ) * ∫ μ in U, μ / μ ∧
      sumPrimeDef_8 p n (convexMeasureDef_828 r U) = (r : ℝ) * (r + 1) / 2 * ∫ μ in U, 1 / μ ∧
      IsConvexMeasureEqPred56 n (convexMeasureDef_828 r U) ∧ IsConvexMeasureLePred148 p (convexMeasureDef_828 r U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold primeSumPrimeDef
    have hi : ∀ i : Fin (r + 1), AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (convexMeasureDef_56 r r γ i) (convexMeasureDef_828 r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := fun i =>
      integral_eq_of_measurable_prime_lem_8 hW hU h_subset_hyp_90 (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hrn) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        ((r : ℝ) ^ 2 + (-2 * r) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_mem_lem_1796, convex_measure_eq_lem_2910]
    ring
  · unfold primePrimeDef_12 primeSumPrimeDef
    have hi : ∀ i : Fin (r + 1), AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (convexMeasureDef_56 r r γ i) ((convexMeasureDef_828 r U ∘ Fin.rev) i) =
        ((i : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := by
      intro i
      have hlt := i.isLt
      have h_step_hyp_32032 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
      rw [Function.comp_apply]
      unfold convexMeasureDef_828
      rw [h_step_hyp_32032]
      exact integral_eq_of_measurable_prime_lem_8 hW hU h_subset_hyp_90 (by omega) (by omega) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        (0 + (r : ℝ) * i + (-1) * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_mem_lem_1796, convex_measure_eq_lem_2910]
    ring
  · unfold sumPrimeDef_10
    have hi : ∀ i : Fin (r + 1), rho r i * ∑ j ∈ Finset.range n,
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_828 r U i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal) =
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ)) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, μ / μ) := fun i =>
      congrArg (rho r i * ·) (sum_integral_mem_of_measurable_prime_lem hW hU h_subset_hyp_90 (le_trans (Nat.sub_le _ _) hrn))
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ) =
        ((r : ℝ) ^ 2 / 2 + (-3 * r / 2) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, μ / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_mem_lem_1796, convex_measure_eq_lem_2910]
    ring
  · unfold sumPrimeDef_8
    have hi : ∀ i : Fin (r + 1), AnalyticZeroFree.Cone.mass_2 p n (convexMeasureDef_828 r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, 1 / μ := fun i =>
      integral_eq_of_measurable_prime_lem hW hU h_subset_hyp_90 (le_trans (Nat.sub_le _ _) hrn)
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ =
        ((r : ℝ) + (-1) * i + 0 * (i : ℝ) ^ 2) * ∫ μ in U, 1 / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_mem_lem_1796]
    ring
  · exact fun i => convex_measure_lt_of_measurable_lem (le_trans (Nat.sub_le _ _) hrn) hU
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · exact convex_measure_le_lem_2324 (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ
    · exact convex_measure_le_lem_2324 (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ

end ArtinDedekindLSeries.Filter.ConvexMeasureNs316
