module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureNs466

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1386

theorem exp_sum_mem_lem_2 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ∑ i ∈ Finset.Ico i₀ i₁, (g.absDef_114 i).indicator (fun _ => (1 : ℝ)) μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  induction i₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    have hle : ∀ a b : ℝ, a ≤ b → g.β * Real.exp (a * g.η) ≤ g.β * Real.exp (b * g.η) := fun a b hab =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab g.val_fld_6058.le)) g.val_fld_5168.le
    have h1 := hle i₀ n (by exact_mod_cast hn)
    have h2 := hle n (n + 1) (by linarith)
    have hu : Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (n * g.η)) ∪ g.absDef_114 n =
        Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η)) := by
      unfold CoreArithmeticNs2422.absDef_114; push_cast; exact Set.Ioc_union_Ioc_eq_Ioc h1 h2
    rw [← hu, Set.indicator_union_of_disjoint]
    unfold CoreArithmeticNs2422.absDef_114
    exact Set.Ioc_disjoint_Ioc_of_le le_rfl

theorem exp_eq_lem_96 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ((g.sumDef_520 i₀ i₁ 0 μ : ℝ≥0) : ℝ) =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  rw [← exp_sum_mem_lem_2 g h]
  simp only [CoreArithmeticNs2422.sumDef_520, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.absDef_114 i <;> simp [Set.indicator, hi]

theorem log_exp_iff_lem {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / β) / h⌋ ↔ β * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ hβ), le_div_iff₀ hβ, mul_comm]

theorem measurable_prop_lem_50 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (IsLogLtPred2 e η h β j₁ j₂) := by
  unfold IsLogLtPred2
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have h1 : Measurable fun μ : ℝ => ⌊Real.log (μ / β) / h⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h)
  exact (measurable_of_countable (sumDef_582 e η h j₁ j₂)).comp h1

theorem sum_mem_lem_2030 (g : CoreArithmeticNs2422) (i₀ i₁ : ℕ) (μ : ℝ) :
    ((g.sumDef_520 i₀ i₁ 0 μ : ℝ≥0) : ℝ) = ∑ i ∈ Finset.Ico i₀ i₁, (g.absDef_114 i).indicator (fun _ => (1 : ℝ)) μ := by
  simp only [CoreArithmeticNs2422.sumDef_520, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.absDef_114 i <;> simp [Set.indicator, hi]

theorem measurable_le_lem_28 (g : CoreArithmeticNs2422) (i₀ i₁ : ℕ) :
    Measurable fun μ => ((g.sumDef_520 i₀ i₁ 0 μ : ℝ≥0) : ℝ) := by
  simp_rw [sum_mem_lem_2030]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

end ConvexMeasureNs1386
end AnalyticZeroFree
