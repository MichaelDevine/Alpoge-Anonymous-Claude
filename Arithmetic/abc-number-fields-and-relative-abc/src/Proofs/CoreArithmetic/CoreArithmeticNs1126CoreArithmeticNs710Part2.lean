import Proofs.CoreArithmetic.CoreArithmeticNs1126ConvexMeasureNs1974Part2
import Proofs.ConvexMeasure.CoreArithmeticNs2056ConvexMeasureLePart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def CoreArithmeticNs710 : Prop :=
  ∀ A : ConvexMeasureReductionNs, (∀ S : A.M.Sub Unit, A.ConvexMeasureNs104 S → ConvexMeasureNs1974.CoreArithmeticNs3170 (core_arithmetic_eq_lem_10314 S)) ∧
    ∀ a b : ConvexMeasureNs1974 A, ConvexMeasureNs1974.CoreArithmeticNs3170 a → ConvexMeasureNs1974.CoreArithmeticNs3170 b → ConvexMeasureNs1974.CoreArithmeticNs3170 (a ⊔ b) ∧ ConvexMeasureNs1974.CoreArithmeticNs3170 (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (ConvexMeasureNs1974.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (ConvexMeasureNs1974.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (ConvexMeasureNs1974.index a ℓ).toReal + ∑' ℓ, w ℓ * (ConvexMeasureNs1974.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.matrixPrimeDef_8 ℓ a.1 b.1

def IsLogPrimeAbsEqZeroPred : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, WittSubspaceNs50.CoreArithmeticStruct494 r Y → WittSubspaceNs50.CoreArithmeticStruct494 r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.ConvexMeasureNs104 (Y j) ∧ A.ConvexMeasureNs104 (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.matrixPrimeDef_8 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (ConvexMeasureNs1974.index (convexMeasureDef_754 r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (WittSubspaceNs50.conv r Y Z i)

def ConvexMeasureNs356 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → ConvexMeasureNs1194 y δ R → ConvexMeasureNs1194 z δ R →
    A.B.suppSumDef ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def CoreArithmeticNs2800 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs1194 y δ R → ConvexMeasureNs1194 z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.matrixPrimeDef_8 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.suppSumDef ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ))

def ConvexMeasureNs636 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs1194 y δ R → ConvexMeasureNs1194 z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 n = 0 →
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y n + (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b z n - A.B.suppSumDef ℓ y z ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b (y ⊞₂ z) n

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
