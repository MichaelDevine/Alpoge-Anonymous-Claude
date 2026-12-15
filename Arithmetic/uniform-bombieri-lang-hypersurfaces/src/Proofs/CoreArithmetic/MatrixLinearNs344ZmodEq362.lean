module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512
public import Proofs.CoreArithmetic.MatrixLinearNs344SqrtEventually2

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_362 : linear_recurrence_le_lem (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_840 : linear_recurrence_le_lem (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem (K := K) p OnePoint.infty = OnePoint.infty := rfl

variable {L : OnePoint K → CoreArithmeticNs2402 M}

open Classical in
theorem core_arithmetic_eq_lem_14710 (hL : ConvexMeasureNs512 p L) (e : ℕ) :
    convexMeasureDef_844 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (linear_recurrence_le_lem p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088]
  have h := convex_measure_eq_of_zmod_lem_584 p L (linear_recurrence_le_lem p (1 : ZMod p))
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rwa [(convex_measure_prop_of_zmod_lem_98 p e _).1, nodes, hL.injDef_56, zmod_eq_lem_840] at h

theorem core_arithmetic_le_lem_2512 (hL : ConvexMeasureNs512 p L) (e : ℕ) (T : MatrixLinearNs1560 M) : dist (T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → CoreArithmeticNs2402 M := fun v => v.elim T.x' fun a => if a = 0 then T.x₀ else T.x₁
  have fib : convexMeasureDef_844 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 1) := by
    refine convex_measure_eq_lem_7620 p _ z _ T.matrixLinearDef_14 ![(0 : K), OnePoint.infty, (1 : K)] (fun v => ?_) (fun v => ?_) fun v => ?_
    · simp
      tauto
    · fin_cases v <;> simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, MatrixLinearNs1560.matrixLinearDef_14, MatrixLinearNs1560.convexMeasureDef_14, IsConvexMeasureExistsPred2]
    · fin_cases v <;> simp [MatrixLinearNs1560.matrixLinearDef_14, z]
  rw [← fib]
  conv_lhs => rw [← core_arithmetic_eq_lem_14710 p hL e]
  refine (sum_eq_zero_lem_60 p _ _ _ _).trans_eq ?_
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp [z]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
