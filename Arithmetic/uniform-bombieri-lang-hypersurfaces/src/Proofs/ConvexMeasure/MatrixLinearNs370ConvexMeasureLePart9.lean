module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart6
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart21
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart20
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs726ZmodEq362
import Proofs.ConvexMeasure.ConvexMeasureNs726ConvexMeasureNs1480

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem ConvexMeasureNs512.convex_measure_le_lem_848 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L) (j : ℕ) :
    ∃ S : ConvexMeasureNs906 M, (∀ y, IsConvexMeasureEqPred28 L y → ∀ a, S.CoreArithmeticNs50 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s)) ≤ 3 / 2 * √M.mass_2 / p ^ j :=
  ConvexMeasureNs726.convex_measure_le_lem_848 p hL ha j

private theorem abs_eq_lem_1030 (S : ConvexMeasureNs906 M) : ConvexMeasureNs726.ConvexMeasureNs1480 p S.mvpoly_poly_weighted_homog_le_lem_2 {y | ∀ a, S.CoreArithmeticNs50 (y.step a)} :=
  ⟨S.convex_measure_eq_of_prime_lem_8 p, fun _ hy _ _ ne => have ne' := (linear_recurrence_le_lem p).injective.ne ne
    (S.convex_measure_eq_lem_6580 ne').convex_measure_iff_lem_44.1 fun a => S.convex_measure_prop_lem_718 (hy a) ne'⟩

private theorem abs_prop_lem_8 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L) :
    ConvexMeasureNs726.ConvexMeasureNs1480 p L {y | IsConvexMeasureEqPred28 L y} := by
  refine .core_arithmetic_prop_of_exp_lem_8 fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.mass_2)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, schemes_curves_eq_lem_248, sum_ne_zero_of_abs_lem⟩ := hL.convex_measure_le_lem_848 p ha j
  exact (((abs_eq_lem_1030 p S).mono schemes_curves_eq_lem_248).core_arithmetic_ne_zero_lem_4 j).approx fun s => (sum_ne_zero_of_abs_lem s).trans hj

private theorem abs_prop_lem_32 (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) :
    ConvexMeasureNs726.ConvexMeasureNs1480 p L {y | IsConvexMeasureEqPred28 L y} := by
  refine .core_arithmetic_prop_of_exp_lem_8 fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, sum_ne_zero_of_abs_lem, abs_le_lem_984⟩ := hL.convex_measure_exists_lem_34 p hM hε
  have h_step_hyp_16618 : ConvexMeasureNs726.ConvexMeasureNs1480 p L' (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ '' {y | IsConvexMeasureEqPred28 L y}) :=
    (abs_prop_lem_8 p hL' ha).mono (Set.forall_mem_image.2 abs_le_lem_984)
  exact (h_step_hyp_16618.approx (L := fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L v)) sum_ne_zero_of_abs_lem).convex_measure_prop_lem_400

theorem convex_measure_eq_of_zmod_lem_234 (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → CoreArithmeticNs2402 M) (hy : ∀ v ∈ C, IsConvexMeasureEqPred28 L (y (linear_recurrence_le_lem p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • L v ⊞₂ y v) (linear_recurrence_le_lem p s) =
      zmodZmodDef_106 C ω • L (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s) :=
  (abs_prop_lem_32 p hM hL).fibre C y hy ω w hw s
end PlacedTensorLiouville.MatrixLinearNs370
