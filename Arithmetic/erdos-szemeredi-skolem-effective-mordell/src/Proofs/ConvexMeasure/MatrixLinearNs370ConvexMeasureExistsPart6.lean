module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticEq
import Proofs.TensorLiouville.CombinatoricsGraphNs794UltraTensorLiouvilleEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem ConvexMeasureNs512.convex_measure_exists_lem_34 (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M' : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
      (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (L' : OnePoint K → CoreArithmeticNs2402 M'),
      ConvexMeasureNs512 p L' ∧ IsConvexMeasureEqZeroPred12 p L' ∧ (∀ s, dist (L' (linear_recurrence_le_lem p s)) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L (linear_recurrence_le_lem p s))) ≤ ε) ∧
      ∀ y, IsConvexMeasureEqPred28 L y → IsConvexMeasureEqPred28 L' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) := by
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have small : ∀ n, CombinatoricsGraphNs794.IsConvexMeasureLtPred44 p i₀ 0 - CombinatoricsGraphNs794.IsConvexMeasureLtPred44 p i₀ n ≤ (⟨ε, hε.le⟩ : ℝ≥0) := fun n => by
    have : CombinatoricsGraphNs794.IsConvexMeasureLtPred44 p i₀ 0 < ε := by simpa [CombinatoricsGraphNs794.IsConvexMeasureLtPred44] using hi
    exact (sub_le_self _ (CombinatoricsGraphNs794.convex_measure_lt_lem_124 i₀ n).le).trans this.le
  obtain ⟨M', φ, hφ, L', matrix_linear_eq_lem_12798, matrix_linear_eq_zero_lem_912, sum_ne_zero_of_abs_lem, abs_le_lem_984⟩ := CombinatoricsGraphNs794.core_arithmetic_eventually_lem_4 (𝒰 := hyperfilter ℕ)
    (fun n => (CombinatoricsGraphNs794.convex_measure_nonempty_lem_20 hM hL i₀ n).some) small (fun n => ⟨_, mul_pos two_pos (CombinatoricsGraphNs794.convex_measure_lt_lem_124 i₀ n),
      Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
        CombinatoricsGraphNs794.abs_eq_lem_116 (fun j => (CombinatoricsGraphNs794.convex_measure_lt_lem_124 i₀ j).le) (CombinatoricsGraphNs794.convex_measure_le_lem_1346 i₀)⟩) hM
  exact ⟨M', φ, hφ, L', matrix_linear_eq_lem_12798, matrix_linear_eq_zero_lem_912, fun s => sum_ne_zero_of_abs_lem _, abs_le_lem_984⟩
end PlacedTensorLiouville.MatrixLinearNs370
