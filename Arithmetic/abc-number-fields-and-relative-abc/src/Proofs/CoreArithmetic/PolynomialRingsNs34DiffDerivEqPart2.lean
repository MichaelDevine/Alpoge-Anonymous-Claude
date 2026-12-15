import Proofs.WittSubspace.PolynomialRingsNs34SchemesCurvesNs34Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

def diff_deriv_eq_lem {A : MatrixLinearNs110} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254

def CoreArithmeticNs2858 : Prop := ∀ (A : MatrixLinearNs110) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  CoreArithmeticNs908.logSumDef_22 A m φ (convexMeasureDef_344 A g U) (convexMeasureDef_344 A g U') = CoreArithmeticNs908.logSumDef_22 A m φ U U'

def CoreArithmeticNs3954 : Prop := ∀ (A : MatrixLinearNs110) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * diff_deriv_eq_lem q Θ x) ≤
      (A.pl q).b T ((A.pl q).nu_2 (x ⊞₂ Θ))

def MatrixLinearNs68 : Prop := ∀ (A : MatrixLinearNs110) (_ : ConvexMeasureNs62 A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.ConvexMeasureReductionNs2 w → A.ConvexMeasureReductionNs2 Θ →
  ConvexMeasureNs2026.ConvexMeasureNs836 w R → ConvexMeasureNs2026.ConvexMeasureNs836 Θ R → 0 < N →
  diff_deriv_eq_lem q (m • Θ) (m • w) ≤ m * (A.suppSumDef q ((N : ℝ≥0) • w) Θ + m * norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N))

def IsCoreArithmeticEqPred3012 : Prop := ArtinGaloisNs674 → PolynomialRingsNs2338
def IsCoreArithmeticEqPred606 : Prop := SchemesCurvesNs34 → PolynomialRingsNs2338 → PolynomialRingsNs2174

structure CoreArithmeticNs96 : Prop where
  polynomial_rings_prop_lem_1164 : PolynomialRingsNs2174
  t1 : PolynomialRingsNs120
  t2 : MatrixLinearNs352
  matrix_linear_le_lem_2088 : PolynomialRingsNs1402
  matrix_linear_lt_lem_352 : PolynomialRingsNs736
  matrix_linear_eq_lem_12402 : PolynomialRingsNs16
  matrix_linear_prop_lem_1706 : MatrixLinearNs2380
  t8 : CoreArithmeticNs2858
  g1 : CoreArithmeticNs3954
  g2 : MatrixLinearNs68

theorem core_arithmetic_prop_lem_3954 (c1 : SchemesCurvesNs34) (c2 : ArtinGaloisNs674) (combinatoricsGraphDef_290 : IsCoreArithmeticEqPred3012) (polynomial_rings_prop_lem_1164 : IsCoreArithmeticEqPred606) (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) (matrix_linear_le_lem_2088 : PolynomialRingsNs1402) (matrix_linear_lt_lem_352 : PolynomialRingsNs736)
    (matrix_linear_eq_lem_12402 : PolynomialRingsNs16) (matrix_linear_prop_lem_1706 : MatrixLinearNs2380)
    (t8 : CoreArithmeticNs2858) (g1 : CoreArithmeticNs3954) (g2 : MatrixLinearNs68) : CoreArithmeticNs96 :=
  ⟨polynomial_rings_prop_lem_1164 c1 (combinatoricsGraphDef_290 c2), t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, t8, g1, g2⟩

end Arithmetic2.E.PolynomialRingsNs34
