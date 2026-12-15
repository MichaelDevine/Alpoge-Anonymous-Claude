module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

def CoreArithmeticNs3832 (A : MatrixLinearNs110) (u : A.M.F) : Prop := ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 ∧ A.F x = u

def IsArtinGaloisEqPred1330 (A : MatrixLinearNs110) : Prop :=
  ∀ (ℓ : Nat.Primes) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16), x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 →
    dist ((A.pl ℓ).nu_2 (A.F x)) ((A.pl ℓ).nu_2 (A.F x')) = dist (A.F x).matrix_linear_eq_lem_3254 (A.F x').matrix_linear_eq_lem_3254

end AnalyticZeroFree
