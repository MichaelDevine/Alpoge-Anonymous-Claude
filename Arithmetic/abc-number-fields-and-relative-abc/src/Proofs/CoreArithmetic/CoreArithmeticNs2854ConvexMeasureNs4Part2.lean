import Proofs.ConvexMeasure.CoreArithmeticNs2854ReductionConvexMeasureReductionPart2
import Proofs.WittSubspace.AllDegreesFormMatrixZmodStruct10Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3364WittSubspaceLe
import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

namespace ConvexMeasureReductionNs
variable (A : ConvexMeasureReductionNs)
def ConvexMeasureNs4 (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y R ∧ A.D y ≤ D
def Below (f : A.CoreArithmeticInjNs2 → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure CoreArithmeticNs2430 (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.WittSubspaceNs624 k
  submoduleZmodDef_2 : ∀ v, E.submoduleZmodDef_2 v = CoreArithmeticNs1622.coreArithmeticDef_22 (N v)
  convexMeasureDef_462 : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  convex_measure_eq_lem_4866 : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def CoreArithmeticNs2430.convex_measure_eq_lem_120 {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) (s : A.CoreArithmeticNs16) :
    A.M.F :=
  C.E.convex_measure_eq_lem_120 ((s : A.F), 1)
end ConvexMeasureReductionNs

def IsPadicValLogPrimeLePred (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def logDef_84 (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : ConvexMeasureReductionNs) (c : ℝ)
structure LogStruct18 : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    IsPadicValLogPrimeLePred (fun ℓ => A.B.suppSumDef ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + c * R * Real.log (2 * R)) ∧
    A.Below (fun P => dist (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ^ 2)
        (fun ℓ => 8 * R * A.B.suppSumDef ℓ y z) ∧
    A.Below (fun P => tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) - tensorLiouvilleDef_126 y z) (fun ℓ => 4 * R * A.B.suppSumDef ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    IsPadicValLogPrimeLePred (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U') (4 - A.deg_ne_lem U - A.deg_ne_lem U') ∧
    A.deg_ne_lem U + A.deg_ne_lem U' - 4 ≤ A.deg_ne_lem (U ⊔ U') ∧ A.deg_ne_lem U + A.deg_ne_lem U' - 4 ≤ A.deg_ne_lem (U ⊓ U') ∧
    A.Below (fun P => ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊔ U')) (A.zmodZmodDef P U ⊔ A.zmodZmodDef P U'))
        (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U') ∧
    A.Below (fun P => ConvexMeasureNs2062.convexMeasureDef_34 (A.zmodZmodDef P (U ⊓ U')) (A.zmodZmodDef P U ⊓ A.zmodZmodDef P U'))
        (fun ℓ => A.B.matrixPrimeDef_8 ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R → -A.deg_ne_lem (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R → A.ConvexMeasureNs4 R (A.d₀.D y) (A.B.prodDef_38 y)

structure LogPrimeAbsStruct : Prop where
  inv : ∀ (q : Nat.Primes) (g : SchemesCurvesNs400) (n : A.X q),
      (∀ T, A.ConvexMeasureNs104 T → A.MatrixLinearNs1182 q (g • n) (A.convexMeasureDef_344 g T) = A.MatrixLinearNs1182 q n T) ∧
    ∀ y, A.ConvexMeasureReductionNs2 y → A.logPrimeDef_12 q (g • n) (g • y) = A.logPrimeDef_12 q n y
  IsSumZmodLePred8 : ∀ (q : Nat.Primes) (n n' : A.X q), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 → (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n' = 0 →
    (∀ T, |A.MatrixLinearNs1182 q n T - A.MatrixLinearNs1182 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logPrimeDef_12 q n y - A.logPrimeDef_12 q n' y| ≤ Real.log q * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.primePrimeDef_26 q S n - A.B.primePrimeDef_26 q T n| ≤ √(ConvexMeasureNs2062.convexMeasureDef_34 S T) * dist n Chain2.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 →
    A.logPrimeDef_12 q n (x • FilteredRingGrading.propIndicator T) = -(x * A.MatrixLinearNs1182 q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 → 1 ≤ R →
      A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z →
    ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R → A.logPrimeDef_12 q n (y ⊞₂ z) ≤
        A.logPrimeDef_12 q n y + A.logPrimeDef_12 q n z + c * R * Real.log (2 * R)
  matrix_linear_le_of_matrix_lem_70 : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 T → 0 ≤
      A.B.logPrimeDef_2 q S T ∧
    A.MatrixLinearNs1182 q n S + A.MatrixLinearNs1182 q n T + A.B.logPrimeDef_2 q S T ≤ A.MatrixLinearNs1182 q n (S ⊔ T) + A.MatrixLinearNs1182 q n (S ⊓ T) + 4
  contNormDef : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0 →
      A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R →
    0 < L → A.ConvexMeasureNs4 (R + L) (A.D y) (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) ∧
    norm_integral_eq_of_measurable_lem (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ∧
    (∀ P, A.primeDef_126 P (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) =
        Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) (A.primeDef_126 P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logPrimeDef_12 q n (Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 (a : ℝ) (L : ℝ≥0) y) - A.logPrimeDef_12 q n y ≤ L * A.MatrixLinearNs1182 q n (y.step l)
  convex_measure_eq_lem_4730 : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 x) + tensorLiouvilleDef_126 T.matrix_linear_eq_lem_3254 Θ.matrix_linear_eq_lem_3254 -
    norm_integral_eq_of_measurable_lem T.matrix_linear_eq_lem_3254 * √(2 * A.B.primeDef_90 q Θ x) ≤ (A.mvpoly_poly_coeff_ne_zero_lem q).b T ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 (x ⊞₂ Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.ConvexMeasureReductionNs2 w → A.ConvexMeasureReductionNs2 Θ →
      ConvexMeasureNs2026.ConvexMeasureNs836 w R → ConvexMeasureNs2026.ConvexMeasureNs836 Θ R →
    0 < N → A.B.primeDef_90 q (m • Θ) (m • w) ≤
        m * (A.B.suppSumDef q ((N : ℝ≥0) • w) Θ + m * norm_integral_eq_of_measurable_lem Θ.matrix_linear_eq_lem_3254 ^ 2 / (2 * N))

structure PrimePrimeStruct8 : Prop where
  le : ∀ (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.logPrimeSumDef_12 q a U U' ∧ A.B.logPrimeSumDef_12 q a U U' ≤ logNorm a * ConvexMeasureNs2062.rel U U'
  det_eq_lem_342 : ∀ (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' h_step_hyp_4496 : A.M.Sub Unit), a ≠ 0 →
    A.B.logPrimeSumDef_12 q a U h_step_hyp_4496 ≤ A.B.logPrimeSumDef_12 q a U U' + A.B.logPrimeSumDef_12 q a U' h_step_hyp_4496
  index : ∀ (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' V : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    A.B.logPrimeSumDef_12 q a (U ⊔ U') V ≤ A.B.logPrimeSumDef_12 q a U V + A.B.logPrimeSumDef_12 q a U' V + A.B.logPrimeDef_2 q U U' ∧
    A.B.logPrimeSumDef_12 q a V (U ⊓ U') ≤ A.B.logPrimeSumDef_12 q a V U + A.B.logPrimeSumDef_12 q a V U' + A.B.logPrimeDef_2 q U U' ∧
    padicValFinrankLogDef q a * ConvexMeasureNs2062.rel U U' - A.B.logPrimeSumDef_12 q a U U' ≤ A.B.logPrimeDef_2 q U U'

structure LinearRecurrenceNs64 : Prop where
  card_exists_fld : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.ConvexMeasureReductionNs2 (z v) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) → Nonempty (A.CoreArithmeticNs2430 k R H N z)
  height : ∀ {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z) (s : A.CoreArithmeticNs16), (∀ v, s ≠ N v) → A.ConvexMeasureNs4 (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * logHeightFinrankDef_2 s + 2 *
        (k * R) * finrankLogDef_16 A.F + logDef_84 c k R H) (C.convex_measure_eq_lem_120 s)
  red : ∀ {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z), ∃ (f : A.CoreArithmeticInjNs2 → ℝ) (g : Nat.Primes → ℝ), A.Below f g ∧
    IsPadicValLogPrimeLePred g (2 * (k * R) * (∑ v, A.D (z v) + logDef_84 c k R H)) ∧ ∀ (P : A.CoreArithmeticInjNs2) (s : A.CoreArithmeticNs16),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittSubspaceNs46 P.1))) → dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 s))
        (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (z v))
                 (coeffDef_52 (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  wittSubspaceDef_534 : ∀ {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.convex_measure_eq_lem_120 u) ≤
      ∑ v, A.D (z v) +
    Real.log u * (norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_120 u).matrix_linear_eq_lem_3254 * (∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_120 u).matrix_linear_eq_lem_3254)) +
        (k + 1) * logDef_2 c k R H
  step : ∀ {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    IsPadicValLogPrimeLePred g (∑ v, A.D (z v) + logDef_84 c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 0))
          ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z) (q : Nat.Primes) (s u : A.CoreArithmeticNs16) (G L : ℕ) (a₀ : ℤ), 2 ≤
      k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.logPrimeSumDef_12 q (u ^ G) ((C.convex_measure_eq_lem_120 0).step a) ((C.convex_measure_eq_lem_120 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.convex_measure_eq_lem_120 0) + logDef_84 c k R H

structure CoreArithmeticNs134 : Prop where
  nonneg : 0 ≤ c
  box : LogStruct18 A c
  twist : LogPrimeAbsStruct A c
  len : PrimePrimeStruct8 A
  polynomial_rings_mem_of_has_deriv_deriv_lem : LinearRecurrenceNs64 A c

def IsCoreArithmeticEqPred1044 : Prop := ∀ A : ConvexMeasureReductionNs, CoreArithmeticNs134 A 2000

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
