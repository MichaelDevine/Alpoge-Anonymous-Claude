import Proofs.CoreArithmetic.CoreArithmeticNs2854CardStruct28Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82)

def finrankLogDef_6 (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def coreArithmeticDef_210 {A : ConvexMeasureReductionNs} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z)
    (s : A.CoreArithmeticNs16) (Q : ℕ) : A.M.F :=
  C.E.convex_measure_eq_lem_120 ((s : A.F), (Q : A.F))

structure PrimeCoprimeStruct (A : ConvexMeasureReductionNs) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z) (s : A.CoreArithmeticNs16) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.ConvexMeasureReductionNs2 (coreArithmeticDef_210 C s Q) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (coreArithmeticDef_210 C s Q) (k * R)
  wittSubspaceDef_534 : ∀ {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.CoreArithmeticNs16) (y : A.M.F),
      A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.CoreArithmeticNs16) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.logPrimeDef_12 q ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y) (coreArithmeticDef_210 C s (q ^ m)) ≤ ∑ v, A.logPrimeDef_12 q ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 y) (z v) +
      m * Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 C s (q ^ m)).matrix_linear_eq_lem_3254 *
          (∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 C s (q ^ m)).matrix_linear_eq_lem_3254)) +
      (k + 1) * logDef_2 c k R H + (k * R : ℝ) ^ 2 * finrankLogDef_6 A.F
  red : ∀ {k R H N z} (C : A.CoreArithmeticNs2430 k R H N z), ∃ (f : A.CoreArithmeticInjNs2 → ℝ) (g : Nat.Primes → ℝ), A.Below f g ∧
    IsPadicValLogPrimeLePred g (2 * (k * R) * (∑ v, A.D (z v) + logDef_84 c k R H)) ∧
        ∀ (P : A.CoreArithmeticInjNs2) (s : A.CoreArithmeticNs16) (Q : ℕ) (σ : WittSubspaceNs46 P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : WittSubspaceNs46 P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : WittSubspaceNs46 P.1))) →
      dist (A.primeDef_126 P (coreArithmeticDef_210 C s Q))
        (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (z v)) (coeffDef_52 σ)) ^ 2 ≤
                 4 * (k * R) * f P

def IsCoreArithmeticExistsPred510 : Prop := ∀ (A₀ : MatrixLinearNs110) (d₀ : ConvexMeasureNs62 A₀) (F : Type) [Field F] [NumberField F],
    IsMatrixPrimeEqPred4 A₀ →
  ∃ (B : CoreArithmeticNs2482 A₀ F) (dg : MatrixStruct10 d₀ B), PrimeCoprimeStruct ⟨F, A₀, d₀, B, dg⟩ 2000

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
