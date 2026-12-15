import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeEqPred42Part2
import Proofs.CoreArithmetic.CoreArithmeticNs134LogLePred24Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1732

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

abbrev ConvexMeasureNs1974 (A : ConvexMeasureReductionNs) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.toCoreArithmeticNs170.Sub Unit

instance (A : ConvexMeasureReductionNs) : IsModularLattice (ConvexMeasureNs1974 A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : ConvexMeasureReductionNs}

def core_arithmetic_eq_lem_10314 (S : A.M.Sub Unit) : ConvexMeasureNs1974 A := (S, fun ℓ => A.B.IsPolynomialRingsExistsPred102 ℓ S)

namespace ConvexMeasureNs1974

def index (a : ConvexMeasureNs1974 A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ a.1) (a.2 ℓ)

structure CoreArithmeticNs3170 (a : ConvexMeasureNs1974 A) : Prop where
  word : A.ConvexMeasureNs104 a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.IsPolynomialRingsExistsPred102 ℓ a.1
  fin : ConvexMeasureNs1732 (index a)

end ConvexMeasureNs1974

def convexMeasureDef_754 (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : ConvexMeasureNs1974 A :=
  WittSubspaceNs50.conv r (fun j => core_arithmetic_eq_lem_10314 (Y j)) (fun j => core_arithmetic_eq_lem_10314 (Z j)) i

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
