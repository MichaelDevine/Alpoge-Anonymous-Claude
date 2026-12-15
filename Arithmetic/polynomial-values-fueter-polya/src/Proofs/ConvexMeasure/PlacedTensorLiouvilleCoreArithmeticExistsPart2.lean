module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearNs112
import Proofs.ConvexMeasure.PlacedTensorLiouvilleZmodZmod
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem Full.Local2.core_arithmetic_exists_of_prime_lem_12 {Z : Full} (P : Nat.Primes) (D : Z.Local2 P) :
    Nonempty (MatrixLinearNs112 Z.convexMeasureDef_504 D.primePrimeDef_18 (PrimeZmodPrimeStruct P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.zmod_eq_lem_794.elim fun r => r.convex_measure_nonempty_lem (K' := AlgebraicClosure (ZMod P.1))

end PlacedTensorLiouville
