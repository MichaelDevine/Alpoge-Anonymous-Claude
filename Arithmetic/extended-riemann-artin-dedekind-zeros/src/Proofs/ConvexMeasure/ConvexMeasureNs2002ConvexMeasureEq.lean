module

public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
import Proofs.ConvexMeasure.IsSaturatedConvexMeasureZmod
import Proofs.ConvexMeasure.IsSaturatedConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1530ConvexMeasureEqPart2
import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.CoreArithmeticNs2430ZmodZmod206
import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableExpEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs2002

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

private theorem convex_measure_eq_lem_6754 {r m k n i₀ kl val_fld_1420 : ℕ} {g : CoreArithmeticNs2422} {f : ℕ → ℕ} (matrix_eq_lem_224 : ∀ μ, absSumZmodDef g f μ ≤ n)
    (h_step_hyp_34514 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + val_fld_1420) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ)
    (hij : (i : ℕ) + j < absSumZmodDef g f μ) :
    matrixLinearDef_962 r m k n g i₀ kl val_fld_1420 i j μ = IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) i j μ := by
  classical
  have hpos : absSumZmodDef g f μ ≠ 0 := by omega
  obtain ⟨t, _, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hμt : μ ∈ g.absDef_114 t := by
    by_contra hc
    exact coeff_ne_zero_of_val_lem (if_neg hc)
  have hft : f t ≠ 0 := by
    intro hc
    exact coeff_ne_zero_of_val_lem (by simp [hc])
  obtain ⟨core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := h_step_hyp_34514 t hft
  have hjn : j < n := lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_lt_of_le hij (matrix_eq_lem_224 μ))
  have hnt : MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i) j μ = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) := by
    unfold MatrixLinearNs28.IsSumLePred86
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_Ico.2 ⟨by omega, polynomial_rings_eq_lem_2624⟩)]
    · simp [if_pos core_arithmetic_eq_lem_1284, Set.indicator_of_mem hμt]
    · intro t' _ ht'
      have hno : μ ∉ g.absDef_114 t' := fun hc => Set.disjoint_left.1 (CoreArithmeticNs2422.disjoint_le_lem_14 g ht') hc hμt
      simp [hno]
  simp only [matrixLinearDef_962, IsSaturated.CoreArithmeticNs1482, if_pos hjn, if_pos hij, hnt]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have h5 : (5 * (m : ℝ≥0)) ≠ 0 := by positivity
    have hc : (5 * (m : ℝ≥0)) * (((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m)) = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) := by
      field_simp
    rw [hc, Nat.cast_add]

private theorem convex_measure_le_lem_1520 {r m k n i₀ kl val_fld_1420 : ℕ} {g : CoreArithmeticNs2422} {f : ℕ → ℕ} (matrix_eq_lem_224 : ∀ μ, absSumZmodDef g f μ ≤ n)
    (h_step_hyp_34514 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + val_fld_1420) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) i j μ ≤ matrixLinearDef_962 r m k n g i₀ kl val_fld_1420 i j μ := by
  by_cases hij : (i : ℕ) + j < absSumZmodDef g f μ
  · exact (convex_measure_eq_lem_6754 matrix_eq_lem_224 h_step_hyp_34514 i j μ hij).ge
  · simp only [IsSaturated.CoreArithmeticNs1482, if_neg hij]
    positivity

private theorem convex_measure_eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {r m k n i₀ kl val_fld_1420 : ℕ} {g : CoreArithmeticNs2422} {f : ℕ → ℕ}
    (matrix_eq_lem_224 : ∀ μ, absSumZmodDef g f μ ≤ n) (h_step_hyp_34514 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + val_fld_1420) (i : Fin (m + 1)) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (matrixLinearDef_962 r m k n g i₀ kl val_fld_1420 i) (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) i) =
      AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) i) (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) i) := by
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef]
  congr 1
  funext μ
  by_cases hij : (i : ℕ) + j < absSumZmodDef g f μ
  · rw [show AnalyticZeroFree.core_arithmetic_prop_lem_2 p (matrixLinearDef_962 r m k n g i₀ kl val_fld_1420 i j) μ = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) i j) μ by
      unfold AnalyticZeroFree.core_arithmetic_prop_lem_2 Set.indicator
      rw [convex_measure_eq_lem_6754 matrix_eq_lem_224 h_step_hyp_34514 i j μ hij]]
  · have h0 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) i j) μ = 0 := by
      simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply, IsSaturated.CoreArithmeticNs1482, hij]
    simp [h0]

theorem convex_measure_prop_of_prime_lem_26 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {n : ℕ} {ϖ : ℝ≥0} {g : CoreArithmeticNs2422} {f : ℕ → ℕ} {r m k i₀ kl val_fld_1420 : ℕ}
    (artin_galois_eq_lem_782 : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : IsSaturated.CoreArithmeticNs2290 P n ϖ (absSumZmodDef g f)) (h_step_hyp_34514 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + val_fld_1420)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : IsConvexMeasureLePred118 δ (IsSaturated.core_arithmetic_eq_lem_134 (w.sys P h7) n ϖ m k (absSumZmodDef g f))
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (matrixLinearDef_962 r m k n g i₀ kl val_fld_1420))) :
    IsConvexMeasureLePred118 (√(4 * δ * √(primeSumPrimeDef P n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)))))
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f))) (IsSaturated.core_arithmetic_eq_lem_134 (w.sys P h7) n ϖ m k (absSumZmodDef g f)) := by
  classical
  have hW : AnalyticZeroFree.IsConvexMeasureIffPred8 := w.matrix_linear_mem_lem_64
  have hmn : m ≤ n := by omega
  have matrix_eq_lem_224 : ∀ μ, absSumZmodDef g f μ ≤ n := hB.le
  have ha : ∀ i, AnalyticZeroFree.ConvexMeasureNs1910 n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) i) := IsSaturated.convex_measure_eq_lem_3920 hB
  have hb : ∀ i, AnalyticZeroFree.ConvexMeasureNs1910 n (matrixLinearDef_962 r m k n g i₀ kl val_fld_1420 i) := fun i => by
    have hsplit : matrixLinearDef_962 r m k n g i₀ kl val_fld_1420 i = ((5 * r - k : ℕ) : ℝ≥0) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n 1 +
        (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i) := by
      funext j μ
      simp only [matrixLinearDef_962, Pi.add_apply, Pi.smul_apply, smul_eq_mul, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
      split_ifs <;> simp
    rw [hsplit]
    exact AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_lem_3072 (ConvexMeasureNs1530.combinatorics_graph_eq_lem_3096 (ConvexMeasureNs1530.convex_measure_prop_of_measurable_lem_60 n) _)
      (ConvexMeasureNs1530.combinatorics_graph_eq_lem_3096 (ConvexMeasureNs1530.convex_measure_prop_lem_356 g hmn i₀ kl val_fld_1420 _) _)
  have he : ∀ E : towerBound → Fin (m + 1) → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 E →
      tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (matrixLinearDef_962 r m k n g i₀ kl val_fld_1420) E)
               (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) E) -
        tensorLiouvilleDef_126 (IsSaturated.core_arithmetic_eq_lem_134 (w.sys P h7) n ϖ m k (absSumZmodDef g f) E)
          (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) E) ≤ 0 := by
    intro E hE
    rw [AnalyticZeroFree.Cone.sum_eq_lem_664 (w.sys P h7) hb ha hE]
    have h1 := IsSaturated.convex_measure_le_of_zmod_lem_104 (w.sys P h7) hW h7 hn hϖ hB artin_galois_eq_lem_782 hE
    have h2 : zmodZmodDef_46 (w.sys P h7) n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) E 0 =
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) E := by
      unfold zmodZmodDef_46
      congr 1
      funext ω
      simp [sumDef_528, matrix_ne_lem_16]
    rw [h2] at h1
    have h3 : ∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 P n (matrixLinearDef_962 r m k n g i₀ kl val_fld_1420 α) (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) α) =
        primeSumPrimeDef P n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) := by
      unfold primeSumPrimeDef
      exact Finset.sum_congr rfl fun α _ => convex_measure_eq_of_prime_lem_12 matrix_eq_lem_224 h_step_hyp_34514 α
    rw [h3]
    linarith
  have key := IsSaturated.convex_measure_prop_of_zmod_lem_80 (w.sys P h7) hW ha hb (fun i j μ _ => convex_measure_le_lem_1520 matrix_eq_lem_224 h_step_hyp_34514 i j μ)
    (IsSaturated.convex_measure_prop_lem_1542 (w.sys P h7) hW h7 hn hϖ hB) hδ h he
  have hfin : (2 : ℝ) * 0 + 4 * δ * √(∑ α, AnalyticZeroFree.Cone.matrixMatrixDef_4 P n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) α)
      (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f) α)) = 4 * δ * √(primeSumPrimeDef P n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f))) := by
    simp only [primeSumPrimeDef, mul_zero, zero_add]
  rwa [hfin] at key

end ArtinDedekindLSeries.Full.ConvexMeasureNs2002
