module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp36
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpSumMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2930

theorem artin_galois_eq_zero_lem_440 (g : CoreArithmeticNs2422) (iA : ℕ) (Q : ℝ) (m : ℕ) (μ : ℝ) :
    IsLogExpNeZeroPred g iA Q m μ = 0 ∨ IsLogExpNeZeroPred g iA Q m μ = 1 := by
  unfold IsLogExpNeZeroPred CoreArithmeticNs2422.sumDef_520
  split_ifs with hm
  · by_cases h : iA + 1 ≤ logDef_6 g iA Q
    · have key := AnalyticZeroFree.ConvexMeasureNs1386.exp_sum_mem_lem_2 g h μ
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (logDef_6 g iA Q), (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logDef_6 g iA Q : ℝ) * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
        rw [NNReal.coe_sum, ← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : μ ∈ g.absDef_114 i <;> simp [Set.indicator, hi]
      rcases Set.indicator_eq_zero_or_self (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((logDef_6 g iA Q : ℝ) * g.η))) (fun _ => (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end ArtinGaloisNs2930

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
