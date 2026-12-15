import Proofs.CoreArithmetic.CoreArithmeticNs2618LogPrime4
import Proofs.ConvexMeasure.ConvexMeasureNs1968Shift
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs2618
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

private theorem sum_mem_lem_446 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_mem_lem_1374 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem core_arithmetic_le_lem_3032 {A : MatrixLinearNs110} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Heights.ConvexMeasureNs1968.convex_measure_le_lem_720]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

private theorem sum_integral_mem_lem_30 {A : MatrixLinearNs110} {y : A.M.F} {R : ℕ}
    (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have matrix_linear_ne_zero_lem_686 := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.core_arithmetic_le_lem_78 (by omega : R ≤ N)).sum_integral_mem_lem_10 χ h₀ h₁,
    ((Heights.ConvexMeasureNs1968.convex_measure_le_lem_4316 a L hy).core_arithmetic_le_lem_78 (by omega : R + L ≤ N)).sum_integral_mem_lem_10 χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [hy.computable_exists_lem_38.high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, core_arithmetic_le_lem_3032, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, core_arithmetic_le_lem_3032, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := sum_mem_lem_1374 (fun j => χ (y.step (j : ℝ))) a M L
  have := sum_mem_lem_446 (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := sum_mem_lem_446 (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L)
    (by omega : a + L ≤ M)
  have := sum_mem_lem_446 (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M)
    (by omega : M ≤ M + L)
  have := sum_mem_lem_446 (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

private theorem core_arithmetic_eq_lem_1502 {A : MatrixLinearNs110} (a c : ℝ) (k : ℝ≥0) :
    Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 a k (FilteredRingGrading.const c : A.M.F) = FilteredRingGrading.const (max (min c a) (c - k)) := by
  ext1
  funext t
  simp only [Heights.ConvexMeasureNs1968.convex_measure_le_lem_720, FilteredRingGrading.convex_measure_le_lem_3048]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

theorem core_arithmetic_eq_lem_8106 : IsPrimeEqZeroPred10 := by
  intro A d q n y R L a hn hfin val_fld_5684 hL
  have h_eq_hyp_7712 := sum_integral_mem_lem_30 val_fld_5684 a L d.deg d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem
  have sum_eq_lem_2338 := sum_integral_mem_lem_30 val_fld_5684 a L (fun S => A.primePrimeDef_26 q S n)
    (prime_eq_zero_lem_42 q n) (witt_subspace_eq_zero_of_prime_lem q hn)
  set z := Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y
  have hz : A.ConvexMeasureReductionNs2 z := hfin.core_arithmetic_le_of_cont_lem Heights.ConvexMeasureNs1968.convex_measure_lt_lem_106
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have contNormDef : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, Heights.ConvexMeasureNs1968.convex_measure_le_lem_4316 a L val_fld_5684, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [ConvexMeasureNs62.D]
    linarith
  · have center : dist y (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)) = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
      have e := FilteredRingGrading.convex_measure_le_lem_2944 hm y (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 e
    calc norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254
        ≤ dist z (FilteredRingGrading.const (max (min (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y) (a : ℝ)) (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y - (L : ℝ≥0)))) :=
          FilteredRingGrading.convex_measure_le_lem_202 hm _ _
      _ = dist z (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y) : A.M.F)) := by
          rw [core_arithmetic_eq_lem_1502]
      _ ≤ dist y (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)) := Heights.ConvexMeasureNs1968.convex_measure_le_lem_2660 _ _
      _ = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := center
  · ext1
    funext c
    rw [MatrixLinearNs110.convex_measure_eq_lem_2754, Heights.ConvexMeasureNs1968.convex_measure_le_lem_720, Heights.ConvexMeasureNs1968.convex_measure_le_lem_720]
    split_ifs <;> rfl
  · obtain ⟨c, hc, matrix_linear_mem_of_val_lem_10⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => logPrimeDef_4 d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ matrix_linear_mem_of_val_lem_10
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [logPrimeDef_4, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [logPrimePrimeDef, logPrimeDef_4, ConvexMeasureNs62.D]
    rw [integral_eq_of_prime_lem_2 q hz.1 hn, integral_eq_of_prime_lem_2 q hfin.1 hn, sum_eq_lem_2338, mul_add]
    linarith

end ExplicitBounds.CoreArithmeticNs2618
