module
public import Proofs.PolynomialRings.CoreArithmeticNs3868PolynomialRingsExists
public import Proofs.MatrixLinear.AbelianHeightsMatrixSumMatrix
public import Proofs.MatrixLinear.AbelianHeightsAbsSumLePart3
public import Proofs.MatrixLinear.AbelianHeightsAbsSumLe
public import Proofs.PolynomialRings.AbelianHeightsPrimitiveAbsLt474
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart31
public import Proofs.CombinatoricsGraph.AbelianHeightsMvpolyPolyNorm
public import Proofs.PolynomialRings.AbelianHeightsPolyMvpolyPoly
public import Proofs.PolynomialRings.AbelianHeightsPolyNatDeg
public import Proofs.LinearRecurrence.AbelianHeightsPolynomialRingsEq
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart14
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart11
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart7

@[expose] public section

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs3868

private lemma core_arithmetic_lt_lem_302 {L B B' : ℕ → ℕ} {g : ℕ} (h : 0 < L g) :
    0 < polynomialRingsDef_158 L B B' g := by
  unfold polynomialRingsDef_158
  positivity

theorem core_arithmetic_dvd_lem_120 : IsPolynomialRingsLePred108 := by
  intro IsConvexMeasureExistsPred82 hC hI h_step_hyp_20534 L B B' c hL hc hB hB' g
  refine ⟨core_arithmetic_lt_lem_302 (hL g).1, fun M hM hdvd => ?_⟩
  have hL' : L g ∣ M :=
    ((dvd_mul_right (L g) (2 * max (B g) 1)).trans (dvd_mul_right _ _)).trans hdvd
  have h2 : 2 * max (B g) 1 ∣ M :=
    ((dvd_mul_left (2 * max (B g) 1) (L g)).trans (dvd_mul_right _ _)).trans hdvd
  have h4 : 4 * max (B' g) 1 ∣ M := (dvd_mul_left _ _).trans hdvd
  exact hI (matrix_mem_lem_94 matrix_linear_eq_lem_914) h_step_hyp_20534
    matrix_linear_eq_lem_9744 matrix_linear_eq_lem_914 prime_eq_lem_94
    polynomial_rings_eq_lem_5800
    (combinatorics_graph_eq_lem_1624 abs_ne_zero_lem_50 polynomial_rings_eq_lem_548)
    linear_recurrence_eq_lem_178 g M hM ((hL g).2 M hM hL')
    (IsConvexMeasureExistsPred82 matrix_linear_eq_lem_14128 core_arithmetic_eq_lem_8582 matrix_linear_eq_lem_914 g
      (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM h2)
    (hC matrix_linear_eq_lem_14128 core_arithmetic_eq_lem_8582 matrix_linear_eq_lem_914
      matrix_linear_eq_lem_2774 g (c g) (B' g) (hc g).1 (hc g).2 (hB' g) M hM h4)

end Arithmetic2.AbelianHeights
