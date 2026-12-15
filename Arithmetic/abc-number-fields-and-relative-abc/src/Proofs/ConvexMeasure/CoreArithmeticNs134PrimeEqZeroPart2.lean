import Proofs.ConvexMeasure.CoreArithmeticNs2056ConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs1968Shift
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs1954

theorem prime_eq_zero_lem_42 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) : A.B.primePrimeDef_26 q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem q).matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem witt_subspace_eq_zero_of_prime_lem (A : ConvexMeasureReductionNs) (q : Nat.Primes) {n : A.X q} (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) :
    A.B.primePrimeDef_26 q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.card_mem_lem_6 (ι := Unit) n.pt.2
  rw [Closed2.matrix_mem_lem_262] at top
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem q).core_arithmetic_eq_lem_14748, top]
  exact mul_eq_zero_of_right _ hn

theorem integral_eq_of_prime_lem_2 (A : ConvexMeasureReductionNs) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) : (A.mvpoly_poly_coeff_ne_zero_lem q).b y n = ∫ c, A.B.primePrimeDef_26 q (y.step c) n := by
  simp only [(A.mvpoly_poly_coeff_ne_zero_lem q).integral_eq_lem_404 y hy n hn, CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220]

theorem core_arithmetic_eq_lem_1502 (A : ConvexMeasureReductionNs) (a c : ℝ) (k : ℝ≥0) :
    Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 a k (FilteredRingGrading.const c : A.M.F) = FilteredRingGrading.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [Heights.ConvexMeasureNs1968.convex_measure_le_lem_720, FilteredRingGrading.convex_measure_le_lem_3048, FilteredRingGrading.convex_measure_le_lem_3048, FilteredRingGrading.convex_measure_le_lem_3048]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem convex_measure_le_lem_2438 (A : ConvexMeasureReductionNs) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    norm_integral_eq_of_measurable_lem (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 a k y).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have center : dist y (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)) = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    have e := FilteredRingGrading.convex_measure_le_lem_2944 hm y (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 e
  calc norm_integral_eq_of_measurable_lem (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 a k y).matrix_linear_eq_lem_3254
      ≤ dist (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 a k y) (FilteredRingGrading.const
          (max (min (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y) a) (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y + -(k : ℝ)))) :=
        FilteredRingGrading.convex_measure_le_lem_202 hm _ _
    _ = dist (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 a k y) (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 a k (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y) : A.M.F)) := by
        rw [core_arithmetic_eq_lem_1502]
    _ ≤ dist y (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)) := Heights.ConvexMeasureNs1968.convex_measure_le_lem_2660 _ _
    _ = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := center

end ConvexMeasureNs1954

open ConvexMeasureNs1954 in
theorem convex_measure_eq_lem_2116 (split : CoreArithmeticNs2056.IsSumIntegralEqZeroPred) : IsPrimeEqZeroPred8 := by
  intro A q n y R L a hn hfin val_fld_5684 hL
  have matrix_linear_eventually_of_mvpoly_poly_lem : A.ConvexMeasureReductionNs2 (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.core_arithmetic_le_of_cont_lem Heights.ConvexMeasureNs1968.convex_measure_lt_lem_106
  have h_eq_hyp_7712 := split A y R val_fld_5684 a L (fun S => A.deg_ne_lem S) A.matrix_linear_eq_zero_lem_1686 A.matrix_log_prime_eq_zero_lem
  have sum_eq_lem_2338 := split A y R val_fld_5684 a L (fun S => A.B.primePrimeDef_26 q S n) (prime_eq_zero_lem_42 A q n) (witt_subspace_eq_zero_of_prime_lem A q hn)
  have h_sum_mem_hyp_148 : ∑ i ∈ Finset.Ioc a (a + L), A.deg_ne_lem (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.sum_le_lem_244 (hfin.2 _)
  refine ⟨⟨matrix_linear_eventually_of_mvpoly_poly_lem, Heights.ConvexMeasureNs1968.convex_measure_le_lem_4316 a L val_fld_5684, ?_⟩, convex_measure_le_lem_2438 A _ _ y, ?_, ?_⟩
  · simp only [ConvexMeasureReductionNs.D]
    linarith
  · intro P
    ext1
    funext c
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_2754, Heights.ConvexMeasureNs1968.convex_measure_le_lem_720, Heights.ConvexMeasureNs1968.convex_measure_le_lem_720]
    split_ifs <;> rfl
  · obtain ⟨l, hl, matrix_linear_mem_of_val_lem_10⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.MatrixLinearNs1182 q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have h_eq_hyp_6952 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.MatrixLinearNs1182 q n (y.step (j : ℝ))) _ matrix_linear_mem_of_val_lem_10
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at h_eq_hyp_6952
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.MatrixLinearNs1182 q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.deg_ne_lem (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.primePrimeDef_26 q (y.step (i : ℝ)) n := by
      simp only [ConvexMeasureReductionNs.MatrixLinearNs1182, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.primePrimeDef_26 q (y.step c) n) =
        Real.log q * (∫ c, A.B.primePrimeDef_26 q ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.primePrimeDef_26 q (y.step (i : ℝ)) n := by
      rw [sum_eq_lem_2338, mul_add]
    simp only [ConvexMeasureReductionNs.logPrimeDef_12, ConvexMeasureReductionNs.D]
    rw [integral_eq_of_prime_lem_2 A q matrix_linear_eventually_of_mvpoly_poly_lem.1 hn, integral_eq_of_prime_lem_2 A q hfin.1 hn]
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
