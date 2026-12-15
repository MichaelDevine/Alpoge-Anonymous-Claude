module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512Part2
public import Proofs.CoreArithmetic.MatrixLinearNs344SqrtEventually2Part2

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_362 : linear_recurrence_le_lem (K := K) p (0 : ZMod p) = (0 : K) := by
  simp [linear_recurrence_le_lem]
omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_840 : linear_recurrence_le_lem (K := K) p (1 : ZMod p) = (1 : K) := by
  simp [linear_recurrence_le_lem]
omit [CharP K p] [IsAlgClosed K] in
theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem (K := K) p OnePoint.infty = OnePoint.infty := by
  simp [linear_recurrence_le_lem]

variable {L : OnePoint K → CoreArithmeticNs2402 M}

open Classical in
theorem core_arithmetic_eq_lem_14710 (hL : ConvexMeasureNs512 p L) (e : ℕ) :
    convexMeasureDef_844 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  let C : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
  have hN : C.map (linear_recurrence_le_lem p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [C, Finset.map_insert, zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088]
  have h := convex_measure_eq_of_zmod_lem_584 p L (linear_recurrence_le_lem p ((1 : ZMod p) : OnePoint (ZMod p))) C e
  rw [(convex_measure_prop_of_zmod_lem_98 p e _).1, hN, hL.injDef_56, zmod_eq_lem_840] at h
  exact h

theorem core_arithmetic_le_lem_2512 (hL : ConvexMeasureNs512 p L) (e : ℕ) (T : MatrixLinearNs1560 M) : dist (T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → CoreArithmeticNs2402 M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have h_step_hyp_26934 : convexMeasureDef_844 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 1) := by
    refine convex_measure_eq_lem_7620 p _ z _ T.matrixLinearDef_14 ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] ?_ ?_ ?_
    · intro v
      simp
      tauto
    · intro v
      fin_cases v <;> simp [MatrixLinearNs1560.matrixLinearDef_14, MatrixLinearNs1560.convexMeasureDef_14, Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, IsConvexMeasureExistsPred2]
    · intro v
      fin_cases v <;> simp [MatrixLinearNs1560.matrixLinearDef_14, z]
  rw [← h_step_hyp_26934, ← core_arithmetic_eq_lem_14710 p hL e]
  refine (sum_eq_zero_lem_60 p _ z _ _).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    core_arithmetic_eq_lem_14710 p hL e]
  simp only [z, OnePoint.coe_eq_coe, one_ne_zero, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty, ite_true, ite_false]
  ring

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
