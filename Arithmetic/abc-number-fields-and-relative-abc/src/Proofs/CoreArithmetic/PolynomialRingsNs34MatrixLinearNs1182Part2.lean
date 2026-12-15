import Proofs.CoreArithmetic.CoreArithmeticNs908LogSum22Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart3
import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSum
import Proofs.MatrixLinear.PlacedTensorLiouvilleNormalMatrixLinearEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureCone
import Proofs.ConvexMeasure.ConvexMeasureNs1968ConvexMeasure616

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

end Arithmetic2.E.PolynomialRingsNs34
