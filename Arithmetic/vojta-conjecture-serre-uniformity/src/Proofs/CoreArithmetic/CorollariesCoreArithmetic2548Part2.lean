module
public import Proofs.AbelianHeights.CorollariesTwistMvpolyPoly18
public import Proofs.AbelianHeights.CorollariesInj46Part2

@[expose] public section

namespace Corollaries

theorem core_arithmetic_prop_lem_2548 (h_step_hyp_29934 : IsSurjIffPred2) (h_step_hyp_6928 : PrimeProdZmodStruct) :
    MatrixDetPrimeStruct :=
  abelian_heights_prop_of_prime_zmod_lem_4 (zmod_exists_of_prime_lem_2 h_step_hyp_29934 h_step_hyp_6928)

end Corollaries
