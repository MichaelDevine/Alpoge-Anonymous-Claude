module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticEqPart2
import Proofs.TensorLiouville.CombinatoricsGraphNs794UltraTensorLiouvilleEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem ConvexMeasureNs512.convex_measure_exists_lem_34 (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L)
    {ε : ℝ} (hε : 0 < ε) : ∃ (M' : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (L' : OnePoint K → CoreArithmeticNs2402 M'),
      ConvexMeasureNs512 p L' ∧ IsConvexMeasureEqZeroPred12 p L' ∧ (∀ s, dist (L' (linear_recurrence_le_lem p s)) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L (linear_recurrence_le_lem p s))) ≤ ε) ∧
      ∀ y, IsConvexMeasureEqPred28 L y → IsConvexMeasureEqPred28 L' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) := by
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt))
  have w := CombinatoricsGraphNs794.convex_measure_lt_lem_124 (p := p) i₀
  have h0 : CombinatoricsGraphNs794.IsConvexMeasureLtPred44 p i₀ 0 < ε := by simpa [CombinatoricsGraphNs794.IsConvexMeasureLtPred44, inv_pow] using hi
  obtain ⟨M', φ, hφ, L', h⟩ := CombinatoricsGraphNs794.core_arithmetic_eventually_lem_4 (𝒰 := hyperfilter ℕ) (ρ := ⟨ε, hε.le⟩)
    (fun n => (CombinatoricsGraphNs794.convex_measure_nonempty_lem_20 hM hL i₀ n).some) (fun n => show _ ≤ ε by linarith [w n])
    (fun n => ⟨_, mul_pos two_pos (w n), Eventually.filter_mono hyperfilter_le_cofinite <|
      Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop n).mono fun _ =>
        CombinatoricsGraphNs794.abs_eq_lem_116 (w · |>.le) (CombinatoricsGraphNs794.convex_measure_le_lem_1346 i₀)⟩) hM
  exact ⟨M', φ, hφ, L', h.1, h.2.1, fun _ => h.2.2.1 _, h.2.2.2⟩
end PlacedTensorLiouville.MatrixLinearNs370
