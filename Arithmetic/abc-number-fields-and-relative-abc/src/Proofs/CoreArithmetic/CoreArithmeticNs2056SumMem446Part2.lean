import Proofs.ConvexMeasure.CoreArithmeticNs2056ConvexMeasureLePart2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056
open PlacedTensorLiouville CoreArithmeticNs3666 Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

private theorem sum_mem_lem_446 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_mem_lem_1374 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem core_arithmetic_le_lem_3032 {A : ConvexMeasureReductionNs} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Heights.ConvexMeasureNs1968.convex_measure_le_lem_720]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem core_arithmetic_eq_lem_10780 : IsSumIntegralEqZeroPred := by
  intro A y R hy a L χ h₀ h₁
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

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2056

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs2514

theorem core_arithmetic_le_of_prime_lem_14 (A : ConvexMeasureReductionNs) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.matrixPrimeDef_8 ℓ S T) : 0 ≤ A.B.logPrimeDef_2 q S T := by
  have h' : Real.log q * A.B.matrixPrimeDef_8 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold CoreArithmeticNs2482.logPrimeDef_2 CoreArithmeticNs2482.logPrimeSumDef
  linarith

end CoreArithmeticNs2514

theorem core_arithmetic_prop_lem_3782 (deg : CoreArithmeticNs2056.IsConvexMeasureLePred40) (summable : CoreArithmeticNs2056.CoreArithmeticNs2180)
    (h_step_hyp_54914 : CoreArithmeticNs2056.IsPrimeLePred92) : IsPrimeLePred122 := by
  intro A q n S T hS hT
  refine ⟨CoreArithmeticNs2514.core_arithmetic_le_of_prime_lem_14 A q (summable A S T hS hT), ?_⟩
  have IsPolyCoeffNatDegLePred6 := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (h_step_hyp_54914 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold ConvexMeasureReductionNs.MatrixLinearNs1182 CoreArithmeticNs2482.logPrimeDef_2
  linarith [hb, IsPolyCoeffNatDegLePred6]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134

end

end
