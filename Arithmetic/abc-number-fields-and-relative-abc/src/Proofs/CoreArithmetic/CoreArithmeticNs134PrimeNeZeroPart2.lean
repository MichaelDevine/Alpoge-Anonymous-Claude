import Proofs.CoreArithmetic.CoreArithmeticNs2854ConvexMeasureNs4Part2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def IsPrimeNeZeroPred24 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.logPrimeSumDef_12 q a U U' ∧ A.B.logPrimeSumDef_12 q a U U' ≤ logNorm a * ConvexMeasureNs2062.rel U U'

def IsPrimeNeZeroPred40 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' h_step_hyp_4496 : A.M.Sub Unit), a ≠ 0 →
    A.B.logPrimeSumDef_12 q a U h_step_hyp_4496 ≤ A.B.logPrimeSumDef_12 q a U U' + A.B.logPrimeSumDef_12 q a U' h_step_hyp_4496

def IsPrimeNeZeroPred42 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' V : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    A.B.logPrimeSumDef_12 q a (U ⊔ U') V ≤ A.B.logPrimeSumDef_12 q a U V + A.B.logPrimeSumDef_12 q a U' V + A.B.logPrimeDef_2 q U U' ∧
    A.B.logPrimeSumDef_12 q a V (U ⊓ U') ≤ A.B.logPrimeSumDef_12 q a V U + A.B.logPrimeSumDef_12 q a V U' + A.B.logPrimeDef_2 q U U' ∧
    padicValFinrankLogDef q a * ConvexMeasureNs2062.rel U U' - A.B.logPrimeSumDef_12 q a U U' ≤ A.B.logPrimeDef_2 q U U'

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def MatrixLinearNs2770 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.ConvexMeasureReductionNs2 (z v) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) → Nonempty (A.CoreArithmeticNs2430 k R H N z)

def MatrixLinearNs1704 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) (s : A.CoreArithmeticNs16),
      (∀ v, s ≠ N v) →
    A.ConvexMeasureNs4 (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * logHeightFinrankDef_2 s + 2 * (k * R) * finrankLogDef_16 A.F +
      logDef_84 2000 k R H) (C.convex_measure_eq_lem_120 s)

def WittSubspaceNs1020 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z),
    ∃ (f : A.CoreArithmeticInjNs2 → ℝ) (g : Nat.Primes → ℝ), A.Below f g ∧
    IsPadicValLogPrimeLePred g (2 * (k * R) * (∑ v, A.D (z v) + logDef_84 2000 k R H)) ∧ ∀ (P : A.CoreArithmeticInjNs2) (s : A.CoreArithmeticNs16),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittSubspaceNs46 P.1))) → dist (A.primeDef_126 P (C.convex_measure_eq_lem_120 s))
        (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (z v))
                 (coeffDef_52 (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def IsLogSumLePred4 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z)
      (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.convex_measure_eq_lem_120 u) ≤ ∑ v, A.D (z v) +
      Real.log u * (norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_120 u).matrix_linear_eq_lem_3254 * (∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_120 u).matrix_linear_eq_lem_3254)) +
          (k + 1) * logDef_2 2000 k R H

def IsPrimeSumExistsPred4 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z), 2 ≤ k →
      (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    IsPadicValLogPrimeLePred g (∑ v, A.D (z v) + logDef_84 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 0))
        ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.convex_measure_eq_lem_120 ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def IsPrimeSumExistsPred : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z)
      (q : Nat.Primes) (s u : A.CoreArithmeticNs16)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.logPrimeSumDef_12 q (u ^ G) ((C.convex_measure_eq_lem_120 0).step a) ((C.convex_measure_eq_lem_120 s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.convex_measure_eq_lem_120 0) + logDef_84 2000 k R H

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134

end

end
