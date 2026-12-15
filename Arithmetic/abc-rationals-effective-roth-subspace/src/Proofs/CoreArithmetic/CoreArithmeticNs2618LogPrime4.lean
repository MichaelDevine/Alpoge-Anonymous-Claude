import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart3
import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSum
import Proofs.MatrixLinear.PlacedTensorLiouvilleNormalMatrixLinearEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureCone
import Proofs.ConvexMeasure.ConvexMeasureNs1968ConvexMeasure616
import Proofs.ConvexMeasure.PlacedTensorLiouvilleBasicConvexMeasureNs1682
import Proofs.CoreArithmetic.CoreArithmeticNs2860LogSum28

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs2618
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

def logPrimeDef_4 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ :=
  d.deg T + Real.log q * A.primePrimeDef_26 q T n

def logPrimePrimeDef (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ :=
  d.D y - Real.log q * (A.pl q).b y n

def logPrimeDef_6 (A : MatrixLinearNs110) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  CoreArithmeticNs2860.logPrimeAbsDef_2 A U U' - Real.log q * A.matrixPrimeDef_8 q U U'

def logSumDef_8 {k : ℕ} (E : WittSubspaceNs624 A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.convex_measure_eq_lem_120 (0, 1)) + 186 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)

abbrev primeDef_246 (A : MatrixLinearNs110) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (T : A.M.Sub Unit) : A.M.Sub Unit :=
  (A.act.hom g).app Unit T

def primeDef_90 {A : MatrixLinearNs110} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).nu_2 x) - tensorLiouvilleDef_126 x.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254

def IsCoreArithmeticExistsPred120 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (E : WittSubspaceNs624 A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
    (u : ℤ) ∣ s → E.MatrixLinearNs2764 (0, 1) → E.MatrixLinearNs2764 ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * CoreArithmeticNs2860.logSumDef_28 A u G ((E.convex_measure_eq_lem_120 (0, 1)).step a) ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) -
          G * k)) ≤
        logSumDef_8 d E

def IsPrimeEqPred94 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (n : A.X q),
    (∀ T, A.primePrimeDef_26 q (primeDef_246 A g T) (g • n) = A.primePrimeDef_26 q T n) ∧
    (∀ T, A.ConvexMeasureNs104 T → logPrimeDef_4 d q (g • n) (primeDef_246 A g T) = logPrimeDef_4 d q n T) ∧
    (∀ y, A.ConvexMeasureReductionNs2 y → logPrimePrimeDef d q (g • n) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = logPrimePrimeDef d q n y) ∧
    ∀ y z, A.suppSumDef q (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g z) = A.suppSumDef q y z

def CoreArithmeticNs3478 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).convex_measure_eq_lem_7024 n = 0 →
    (A.pl q).convex_measure_eq_lem_7024 n' = 0 →
    (∀ T, |logPrimeDef_4 d q n T - logPrimeDef_4 d q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |logPrimePrimeDef d q n y - logPrimePrimeDef d q n' y| ≤ Real.log q * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n')) ∧
    (∀ S T : A.M.Sub Unit, |A.primePrimeDef_26 q S n - A.primePrimeDef_26 q T n| ≤ √(ConvexMeasureNs2062.convexMeasureDef_34 S T) * dist n Chain2.o) ∧
    (∀ y, A.ConvexMeasureReductionNs2 y → -logPrimePrimeDef d q n y ≤ Real.log q * dist n Chain2.o * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) ∧
    ∀ y w : A.M.F, logPrimePrimeDef d q ((A.pl q).nu_2 w) y ≤ d.D y - Real.log q * tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 w.matrix_linear_eq_lem_3254

def IsPrimeEqZeroPred20 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (n : A.X q), (A.pl q).convex_measure_eq_lem_7024 n = 0 →
    (∀ (T : A.M.Sub Unit) (c : ℝ≥0),
      logPrimePrimeDef d q n (c • FilteredRingGrading.propIndicator T) = -(c * logPrimeDef_4 d q n T)) ∧
    ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.IsLogLePred24 C → 1 ≤ R → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R →
      ConvexMeasureNs2026.ConvexMeasureNs836 z R →
      logPrimePrimeDef d q n (y ⊞₂ z) ≤
        logPrimePrimeDef d q n y + logPrimePrimeDef d q n z + C * R * Real.log (2 * R)

def IsPrimeLePred122 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (n : A.X q)
    (S T : A.M.Sub Unit), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 T → 0 ≤ logPrimeDef_6 A q S T ∧
    logPrimeDef_4 d q n S + logPrimeDef_4 d q n T + logPrimeDef_6 A q S T ≤
      logPrimeDef_4 d q n (S ⊔ T) + logPrimeDef_4 d q n (S ⊓ T) + 4

def IsPrimeEqZeroPred10 : Prop :=
  ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
    (A.pl q).convex_measure_eq_lem_7024 n = 0 → A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R → 0 < L →
    A.ConvexMeasureReductionNs2 (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) ∧
    ConvexMeasureNs2026.ConvexMeasureNs836 (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
    d.D (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
    norm_integral_eq_of_measurable_lem (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ∧
    (∀ P, A.primeDef_126 P (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) =
      Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) (A.primeDef_126 P y)) ∧ ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
      logPrimePrimeDef d q n (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) - logPrimePrimeDef d q n y ≤
        L * logPrimeDef_4 d q n (y.step c)

def IsPrimeLePred30 : Prop :=
  ∀ (A : MatrixLinearNs110) (_ : ConvexMeasureNs62 A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → CoreArithmeticNs2860.logSumDef_28 A m φ U U' ≤ CoreArithmeticNs2860.logSumDef_28
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m → CoreArithmeticNs2860.logSumDef_28 A m φ (U ⊔
        U') V ≤
          CoreArithmeticNs2860.logSumDef_28 A m φ U V + CoreArithmeticNs2860.logSumDef_28 A m φ U' V + logPrimeDef_6 A q U
              U' ∧
        CoreArithmeticNs2860.logSumDef_28 A m φ V (U ⊓ U') ≤
          CoreArithmeticNs2860.logSumDef_28 A m φ V U + CoreArithmeticNs2860.logSumDef_28 A m φ V U' + logPrimeDef_6 A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * ConvexMeasureNs2062.rel U U' - CoreArithmeticNs2860.logSumDef_28 A (m f) (φ f) U U') ≤
        logPrimeDef_6 A q U U'

def IsCoreArithmeticEqPred2418 : Prop :=
  ∀ (A : MatrixLinearNs110) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
    CoreArithmeticNs2860.logSumDef_28 A m φ (primeDef_246 A g U) (primeDef_246 A g U') = CoreArithmeticNs2860.logSumDef_28
        A m φ U U'

def IsPrimeLePred80 : Prop :=
  ∀ (A : MatrixLinearNs110) (q : Nat.Primes) (x Θ T : A.M.F),
    (A.pl q).b T ((A.pl q).nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * primeDef_90 q Θ x) ≤
      (A.pl q).b T ((A.pl q).nu_2 (x ⊞₂ Θ))

def IsPrimeLePred52 : Prop :=
  ∀ (A : MatrixLinearNs110) (_ : ConvexMeasureNs62 A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ)
    (m : ℝ≥0), A.ConvexMeasureReductionNs2 w → A.ConvexMeasureReductionNs2 Θ → ConvexMeasureNs2026.ConvexMeasureNs836 w R → ConvexMeasureNs2026.ConvexMeasureNs836 Θ R → 0 < N →
    primeDef_90 q (m • Θ) (m • w) ≤ m * (A.suppSumDef q ((N : ℝ≥0) • w) Θ + m * norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N))

structure CoreArithmeticStruct402 : Prop where
  val_fld_2686 : IsCoreArithmeticExistsPred120
  core_arithmetic_eq_lem_2864 : IsPrimeEqPred94
  lipschitz : CoreArithmeticNs3478
  abs_eq_zero_lem_246 : IsPrimeEqZeroPred20
  val_fld_5808 : IsPrimeLePred122
  core_arithmetic_eq_lem_8106 : IsPrimeEqZeroPred10
  logSumDef_28 : IsPrimeLePred30
  core_arithmetic_eq_lem_3624 : IsCoreArithmeticEqPred2418
  convex_measure_eq_lem_4730 : IsPrimeLePred80
  primeDef_90 : IsPrimeLePred52

end ExplicitBounds.CoreArithmeticNs2618
