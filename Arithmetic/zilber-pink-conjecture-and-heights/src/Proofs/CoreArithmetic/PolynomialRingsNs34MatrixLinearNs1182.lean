import Proofs.CoreArithmetic.CoreArithmeticNs908LogSum22
import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart5
import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSumPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleNormalMatrixLinearEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.ConvexMeasureNs1968ConvexMeasure616Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

def MatrixLinearNs1182 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.primePrimeDef_26 q T n

def logPrimeDef_12 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n

def logPrimeDef_2 (A : MatrixLinearNs110) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  CoreArithmeticNs908.logPrimeAbsDef A U U' - Real.log q * A.matrixPrimeDef_8 q U U'

def WittSubspaceNs134 {k : ℕ} (E : WittSubspaceNs624 A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.convex_measure_eq_lem_120 (0, 1)) + 186 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)

abbrev convexMeasureDef_344 (A : MatrixLinearNs110) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T

def IsDisjointExistsPred12 (I : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : Prop := ∃ K, Disjoint I K ∧ Renaming g.1 K

structure WittSubspaceWeightsNs (A : MatrixLinearNs110) (I : Finset CombinatoricsGraphNs16) (Φ : A.M.F → ℝ) (CombinatoricsGraphNs470 : ℕ) (a a' μ : ℝ) : Prop where
  box : ∀ y z, A.ConvexMeasureReductionNs2 y → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 y CombinatoricsGraphNs470 → ConvexMeasureNs2026.ConvexMeasureNs836 z CombinatoricsGraphNs470 → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ g y, IsDisjointExistsPred12 I g → A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y CombinatoricsGraphNs470 → Φ y - a' * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ Φ (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y)
  le : ∀ y, A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y CombinatoricsGraphNs470 → Φ y ≤ a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254

end Arithmetic2.E.PolynomialRingsNs34
