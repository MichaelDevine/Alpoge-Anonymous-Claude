import Proofs.CoreArithmetic.CoreArithmeticNs2854ConvexMeasureNs4Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def IsPrimeEqPred42 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (g : SchemesCurvesNs400) (n : A.X q),
      (∀ T, A.ConvexMeasureNs104 T → A.MatrixLinearNs1182 q (g • n) (A.convexMeasureDef_344 g T) = A.MatrixLinearNs1182 q n T) ∧
    ∀ y, A.ConvexMeasureReductionNs2 y → A.logPrimeDef_12 q (g • n) (g • y) = A.logPrimeDef_12 q n y

def CoreArithmeticNs3478 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n n' : A.X q), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 → (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n' = 0 →
    (∀ T, |A.MatrixLinearNs1182 q n T - A.MatrixLinearNs1182 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logPrimeDef_12 q n y - A.logPrimeDef_12 q n' y| ≤ Real.log q * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.primePrimeDef_26 q S n - A.B.primePrimeDef_26 q T n| ≤ √(ConvexMeasureNs2062.convexMeasureDef_34 S T) * dist n Chain2.o

def ConvexMeasureNs220 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 →
    A.logPrimeDef_12 q n (x • FilteredRingGrading.propIndicator T) = -(x * A.MatrixLinearNs1182 q n T)

def IsLogPrimeEqZeroPred4 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 → 1 ≤ R →
      A.ConvexMeasureReductionNs2 y →
    A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    A.logPrimeDef_12 q n (y ⊞₂ z) ≤ A.logPrimeDef_12 q n y + A.logPrimeDef_12 q n z + 2000 * R * Real.log (2 * R)

def IsPrimeLePred122 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 T → 0 ≤
      A.B.logPrimeDef_2 q S T ∧
    A.MatrixLinearNs1182 q n S + A.MatrixLinearNs1182 q n T + A.B.logPrimeDef_2 q S T ≤ A.MatrixLinearNs1182 q n (S ⊔ T) + A.MatrixLinearNs1182 q n (S ⊓ T) + 4

def IsPrimeEqZeroPred8 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 →
      A.ConvexMeasureReductionNs2 y →
    ConvexMeasureNs2026.ConvexMeasureNs836 y R → 0 < L → A.ConvexMeasureNs4 (R + L) (A.D y) (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) ∧
    norm_integral_eq_of_measurable_lem (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ∧
    (∀ P, A.primeDef_126 P (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) =
        Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) (A.primeDef_126 P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logPrimeDef_12 q n (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) - A.logPrimeDef_12 q n y ≤ L * A.MatrixLinearNs1182 q n (y.step l)

def IsPrimeLePred64 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (x Θ T : A.M.F), (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 -
    norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * A.B.primeDef_90 q Θ x) ≤ (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (x ⊞₂ Θ))

def IsPrimeLePred14 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.ConvexMeasureReductionNs2 w → A.ConvexMeasureReductionNs2 Θ →
      ConvexMeasureNs2026.ConvexMeasureNs836 w R →
    ConvexMeasureNs2026.ConvexMeasureNs836 Θ R → 0 < N →
    A.B.primeDef_90 q (m • Θ) (m • w) ≤ m *
        (A.B.suppSumDef q ((N : ℝ≥0) • w) Θ + m * norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
