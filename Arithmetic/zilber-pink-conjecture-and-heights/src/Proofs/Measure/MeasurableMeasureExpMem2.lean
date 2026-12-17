module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Finset.ExpLogFinsetDefs

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs4418

theorem exp_finset_mem_lem_2 (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ∑ i ∈ Finset.Ico i₀ i₁, (g.aux_sym_2084 i).indicator (fun _ => (1 : ℝ)) μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  induction i₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    have hle : ∀ a b : ℝ, a ≤ b → g.β * Real.exp (a * g.η) ≤ g.β * Real.exp (b * g.η) := fun a b hab =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab g.fld_2681.le)) g.fld_2271.le
    have h1 := hle i₀ n (by exact_mod_cast hn)
    have h2 := hle n (n + 1) (by linarith)
    have hu : Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (n * g.η)) ∪ g.aux_sym_2084 n =
        Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η)) := by
      unfold aux_sym_6503.aux_sym_2084; push_cast; exact Set.Ioc_union_Ioc_eq_Ioc h1 h2
    rw [← hu, Set.indicator_union_of_disjoint]
    unfold aux_sym_6503.aux_sym_2084
    exact Set.Ioc_disjoint_Ioc_of_le le_rfl

theorem exp_indicator_lem (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ((g.nnrealFinsetIndicatorDef_9 i₀ i₁ 0 μ : ℝ≥0) : ℝ) =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  rw [← exp_finset_mem_lem_2 g h]
  simp only [aux_sym_6503.nnrealFinsetIndicatorDef_9, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.aux_sym_2084 i <;> simp [Set.indicator, hi]

theorem exp_log_iff_lem {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / β) / h⌋ ↔ β * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ hβ), le_div_iff₀ hβ, mul_comm]

theorem measurable_lem_115 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logDef_107 e η h β j₁ j₂) := by
  unfold logDef_107
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have h1 : Measurable fun μ : ℝ => ⌊Real.log (μ / β) / h⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h)
  exact (measurable_of_countable (finsetSumDef_141 e η h j₁ j₂)).comp h1

theorem nnreal_finset_eq_lem_6 (g : aux_sym_6503) (i₀ i₁ : ℕ) (μ : ℝ) :
    ((g.nnrealFinsetIndicatorDef_9 i₀ i₁ 0 μ : ℝ≥0) : ℝ) = ∑ i ∈ Finset.Ico i₀ i₁, (g.aux_sym_2084 i).indicator (fun _ => (1 : ℝ)) μ := by
  simp only [aux_sym_6503.nnrealFinsetIndicatorDef_9, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.aux_sym_2084 i <;> simp [Set.indicator, hi]

theorem measurable_lem_87 (g : aux_sym_6503) (i₀ i₁ : ℕ) :
    Measurable fun μ => ((g.nnrealFinsetIndicatorDef_9 i₀ i₁ 0 μ : ℝ≥0) : ℝ) := by
  simp_rw [nnreal_finset_eq_lem_6]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

end AuxNs4418
end aux_sym_9833
