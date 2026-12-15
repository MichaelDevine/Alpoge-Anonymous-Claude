import Proofs.CoreArithmetic.WittSubspaceNs334ConvexMeasureNs1842

open MeasureTheory
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs1842

theorem convex_measure_iff_lem_268 (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem convex_measure_eq_zero_lem_884 {A : ConvexMeasureReductionNs} {y : A.M.F} {R : ℕ} (hl : ConvexMeasureNs2026.ConvexMeasureNs836 y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.deg_ne_lem (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, ConvexMeasureReductionNs.matrix_log_prime_eq_zero_lem]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, ConvexMeasureReductionNs.matrix_linear_eq_zero_lem_1686]

theorem sum_mem_lem_206 {A : ConvexMeasureReductionNs} {y : A.M.F} {R : ℕ} (hl : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (a : ℝ) :
    A.deg_ne_lem (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.deg_ne_lem (y.step i)) a := by
  simp only [Set.indicator_apply, convex_measure_iff_lem_268, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact convex_measure_eq_zero_lem_884 hl h

theorem integral_eq_lem_130 (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end ConvexMeasureNs1842

theorem integrable_mem_lem_2 : ConvexMeasureNs1842 := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.deg_ne_lem (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [ConvexMeasureReductionNs.D, funext (ConvexMeasureNs1842.sum_mem_lem_206 hl), integral_finsetSum _ hint]
  simp only [ConvexMeasureNs1842.integral_eq_lem_130]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
