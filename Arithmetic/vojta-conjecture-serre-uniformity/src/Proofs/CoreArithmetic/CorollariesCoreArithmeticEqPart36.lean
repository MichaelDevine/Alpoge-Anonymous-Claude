module
public import Proofs.AbelianHeights.CorollariesIdealNormIdeal
public import Proofs.CoreArithmetic.WittSubspaceNs102DiscrAbsFinrank

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_3550 : AbelianHeightsStruct20 :=
  fun _ _ _ _ _ _ hj0 hj1 core_arithmetic_eq_lem_23628 hn hM => WittSubspaceNs102.witt_subspace_le_lem_518 hj0 hj1 core_arithmetic_eq_lem_23628 hn hM

theorem core_arithmetic_eq_lem_21084 : AbelianHeightsStruct166 :=
  fun _ _ _ _ _ habc hκ _ _ _ _ hj0 hj1 core_arithmetic_eq_lem_23628 hn hM hE hθ =>
    WittSubspaceNs102.core_arithmetic_le_lem_2732 habc hκ hj0 hj1 core_arithmetic_eq_lem_23628 hn hM hE hθ

end Corollaries
