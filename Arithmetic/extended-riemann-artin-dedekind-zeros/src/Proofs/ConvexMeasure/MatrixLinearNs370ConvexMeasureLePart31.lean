module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart14
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart47
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart46
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs726ZmodEq362Part2
import Proofs.ConvexMeasure.ConvexMeasureNs726ConvexMeasureNs1480Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem ConvexMeasureNs512.convex_measure_le_lem_848 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L)
    (j : ℕ) : ∃ S : ConvexMeasureNs906 M, (∀ y, IsConvexMeasureEqPred28 L y → ∀ a, S.CoreArithmeticNs50 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s)) ≤ 3 / 2 * √M.mass_2 / p ^ j :=
  ConvexMeasureNs726.convex_measure_le_lem_848 p hL ha j

private theorem abs_prop_lem_8 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L) :
    ConvexMeasureNs726.ConvexMeasureNs1480 p L {y | IsConvexMeasureEqPred28 L y} := by
  refine ConvexMeasureNs726.ConvexMeasureNs1480.core_arithmetic_prop_of_exp_lem_8 fun ε hε => ?_
  have lim : Tendsto (fun j : ℕ => (3 / 2 * √M.mass_2 / p ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))
  obtain ⟨j, hj⟩ := (lim.eventually (eventually_le_nhds hε)).exists
  obtain ⟨S, schemes_curves_eq_lem_248, sum_ne_zero_of_abs_lem⟩ := ConvexMeasureNs512.convex_measure_le_lem_848 p hL ha j
  have mvpoly_poly_weighted_homog_le_lem_2 : ConvexMeasureNs726.ConvexMeasureNs1480 p S.mvpoly_poly_weighted_homog_le_lem_2 {y | IsConvexMeasureEqPred28 L y} := ⟨fun C y hy ω w hw s =>
    S.convex_measure_eq_of_prime_lem_8 p C y (fun v core_arithmetic_eq_lem_15176 => schemes_curves_eq_lem_248 _ (hy v core_arithmetic_eq_lem_15176)) ω w hw s, fun y hy _ _ ne =>
    have h := (linear_recurrence_le_lem p).injective.ne ne
    (S.convex_measure_eq_lem_6580 h).convex_measure_iff_lem_44.1 fun a => S.convex_measure_prop_lem_718 (schemes_curves_eq_lem_248 y hy a) h⟩
  exact (mvpoly_poly_weighted_homog_le_lem_2.core_arithmetic_ne_zero_lem_4 j).approx fun s => (sum_ne_zero_of_abs_lem s).trans hj

theorem convex_measure_eq_of_zmod_lem_234 (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L)
    (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → CoreArithmeticNs2402 M) (hy : ∀ v ∈ C, IsConvexMeasureEqPred28 L (y (linear_recurrence_le_lem p v)))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v)
    (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • L v ⊞₂ y v) (linear_recurrence_le_lem p s) =
      zmodZmodDef_106 C ω • L (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s) := by
  refine (ConvexMeasureNs726.ConvexMeasureNs1480.core_arithmetic_prop_of_exp_lem_8 (Y := {y | IsConvexMeasureEqPred28 L y}) fun ε hε => ?_).fibre C y hy ω w hw s
  obtain ⟨M', φ, hφ, L', hL', ha', sum_ne_zero_of_abs_lem, abs_le_lem_984⟩ := ConvexMeasureNs512.convex_measure_exists_lem_34 p hM hL hε
  refine ConvexMeasureNs726.ConvexMeasureNs14.convex_measure_prop_lem_400 (φ := φ) (hφ := hφ) <|
    ((abs_prop_lem_8 p hL' ha').mono ?_).approx sum_ne_zero_of_abs_lem
  rintro _ ⟨y, hy, rfl⟩; exact abs_le_lem_984 y hy

end PlacedTensorLiouville.MatrixLinearNs370
