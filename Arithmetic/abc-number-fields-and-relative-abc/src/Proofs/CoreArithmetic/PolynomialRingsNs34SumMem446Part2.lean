import Proofs.WittSubspace.PolynomialRingsNs34SchemesCurvesNs34Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1968Shift
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

theorem sum_mem_lem_446 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

theorem sum_mem_lem_1374 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

theorem core_arithmetic_le_lem_3032 {A : MatrixLinearNs110} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Heights.ConvexMeasureNs1968.convex_measure_le_lem_720]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem sum_integral_mem_lem_30 {A : MatrixLinearNs110} {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R)
    (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have h_step_hyp_10622 : ConvexMeasureNs2026.ConvexMeasureNs836 y (R + L + a.natAbs) := hy.core_arithmetic_le_lem_78 (by omega)
  have hrM : ConvexMeasureNs2026.ConvexMeasureNs836 (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Heights.ConvexMeasureNs1968.convex_measure_le_lem_4316 a L hy).core_arithmetic_le_lem_78 (by omega)
  have hyI := h_step_hyp_10622.sum_integral_mem_lem_10 χ h₀ h₁
  have h_integral_hyp : ∫ c, χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.sum_integral_mem_lem_10 χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI h_integral_hyp
  have h_step_hyp_14068 : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have h_le_hyp_4022 : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high h_step_hyp_16080
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.computable_exists_lem_38.high _ hj', h₀]
    have hyS := sum_mem_lem_446 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have h_le_hyp_10764 := sum_mem_lem_446 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have h_le_hyp_1814 := sum_mem_lem_446 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := sum_mem_lem_446 (fun i =>
        χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have h_coeff_eq_hyp_48 := sum_mem_lem_1374 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [core_arithmetic_le_lem_3032, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [core_arithmetic_le_lem_3032, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) h_integral_hyp).symm

theorem core_arithmetic_eq_lem_1502 {A : MatrixLinearNs110} (a c : ℝ) (k : ℝ≥0) :
    Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 a k (FilteredRingGrading.const c : A.M.F) = FilteredRingGrading.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [Heights.ConvexMeasureNs1968.convex_measure_le_lem_720, FilteredRingGrading.convex_measure_le_lem_3048, FilteredRingGrading.convex_measure_le_lem_3048, FilteredRingGrading.convex_measure_le_lem_3048]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem core_arithmetic_eq_lem_6500 : PolynomialRingsNs16 := by
  intro A d q n y R L a hn hfin val_fld_5684 hL
  have matrix_linear_eventually_of_mvpoly_poly_lem : A.ConvexMeasureReductionNs2 (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.core_arithmetic_le_of_cont_lem Heights.ConvexMeasureNs1968.convex_measure_lt_lem_106
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have h_eq_hyp_7712 := sum_integral_mem_lem_30 val_fld_5684 a L (fun S => d.deg S) d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem
  have sum_eq_lem_2338 := sum_integral_mem_lem_30 val_fld_5684 a L (fun S => A.primePrimeDef_26 q S n) (prime_eq_zero_lem_42 q n)
      (witt_subspace_eq_zero_of_prime_lem q hn)
  have h_sum_mem_hyp_148 : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨matrix_linear_eventually_of_mvpoly_poly_lem, Heights.ConvexMeasureNs1968.convex_measure_le_lem_4316 a L val_fld_5684, ?_, ?_, ?_, ?_⟩
  · simp only [ConvexMeasureNs62.D]
    linarith
  · have center : dist y (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)) = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
      have e := FilteredRingGrading.convex_measure_le_lem_2944 hm y (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 e
    calc norm_integral_eq_of_measurable_lem (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).matrix_linear_eq_lem_3254
        ≤ dist (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y)
            (FilteredRingGrading.const (max (min (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y) (a : ℝ)) (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y + -((L : ℝ≥0) : ℝ)))) :=
          FilteredRingGrading.convex_measure_le_lem_202 hm _ _
      _ = dist (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y)
            (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y) : A.M.F)) := by
              rw [core_arithmetic_eq_lem_1502]
      _ ≤ dist y (FilteredRingGrading.const (FilteredRingGrading.integrable_integral_eq_of_tendsto_lem y)) := Heights.ConvexMeasureNs1968.convex_measure_le_lem_2660 _ _
      _ = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := center
  · intro P
    ext1
    funext c
    rw [MatrixLinearNs110.convex_measure_eq_lem_2754, Heights.ConvexMeasureNs1968.convex_measure_le_lem_720, Heights.ConvexMeasureNs1968.convex_measure_le_lem_720]
    split_ifs <;> rfl
  · obtain ⟨c, hc, matrix_linear_mem_of_val_lem_10⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => MatrixLinearNs1182 d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have h_eq_hyp_6952 := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => MatrixLinearNs1182 d q n (y.step (j : ℝ))) _ matrix_linear_mem_of_val_lem_10
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at h_eq_hyp_6952
    have expand : ∑ i ∈ Finset.Ioc a (a + L), MatrixLinearNs1182 d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.primePrimeDef_26 q (y.step (i : ℝ)) n := by
      simp only [MatrixLinearNs1182, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.primePrimeDef_26 q (y.step c) n) =
        Real.log q * (∫ c, A.primePrimeDef_26 q ((Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.primePrimeDef_26 q (y.step (i : ℝ)) n := by
      rw [sum_eq_lem_2338, mul_add]
    simp only [logPrimeDef_12, ConvexMeasureNs62.D]
    rw [integral_eq_of_prime_lem_2 q matrix_linear_eventually_of_mvpoly_poly_lem.1 hn, integral_eq_of_prime_lem_2 q hfin.1 hn]
    linarith

end Arithmetic2.E.PolynomialRingsNs34
