import Proofs.CoreArithmetic.BoxCoreArithmeticEqPart6
import Proofs.CoreArithmetic.CoreArithmeticNs1126CoreArithmeticNs710Part2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def primeDef_280 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.IsPolynomialRingsExistsPred102 ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def CoreArithmeticNs3882 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    A.B.suppSumDef ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (primeDef_280 A ℓ y z R i).toReal

def CoreArithmeticNs528 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y z : A.M.F) (R : ℕ) (i : ℤ), A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    (∀ ℓ, primeDef_280 A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (primeDef_280 A ℓ y z R i).toReal

def ConvexMeasureNs2128 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    IsPadicValLogPrimeLePred (fun ℓ => A.B.suppSumDef ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R))

def CoreArithmeticNs3782 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P)) (i : ℤ), A.ConvexMeasureReductionNs2 y →
    A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    ∑ τ ∈ s, ConvexMeasureNs2062.rel ((A.primeDef_126 ⟨P, τ⟩ (y ⊞₂ z)).step (i : ℝ)) ((A.primeDef_126 ⟨P, τ⟩ y ⊞₂ A.primeDef_126 ⟨P, τ⟩ z).step (i : ℝ)) ≤
      A.dim * (primeDef_280 A P y z R i).toReal

def ConvexMeasureNs1046 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P)), A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z →
    ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂FilteredRingGrading.complex_analytic_eq_lem_698 (A.primeDef_126 ⟨P, τ⟩ (y ⊞₂ z)) (A.primeDef_126 ⟨P, τ⟩ y ⊞₂ A.primeDef_126 ⟨P, τ⟩ z) ≤
      A.dim * (2 * A.B.suppSumDef P y z)

def ConvexMeasureNs1774 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y R → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    A.Below (fun P => dist (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) ^ 2) (fun ℓ => 8 * R * A.B.suppSumDef ℓ y z) ∧
    A.Below (fun P => tensorLiouvilleDef_126 (A.primeDef_126 P y) (A.primeDef_126 P z) - tensorLiouvilleDef_126 y z) (fun ℓ => 4 * R * A.B.suppSumDef ℓ y z)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
