module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

def IsPrimeEqPred92 (A : MatrixLinearNs110) : Prop :=
  ∀ (P : Nat.Primes) {ι : Type} [Fintype ι] (S S' : A.M.Sub ι),
    (A.pl P).T.artinGaloisDef_56 ((A.pl P).T.coreArithmeticDef_804 1 (A.IsPolynomialRingsExistsPred102 P S) ⊓ (A.pl P).T.coreArithmeticDef_804 1 (A.IsPolynomialRingsExistsPred102 P S')) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) (A.red P S ⊓ A.red P S')

end AnalyticZeroFree
