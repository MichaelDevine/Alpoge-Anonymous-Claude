module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmetic2810
public import Proofs.ArtinGalois.MatrixLinearNs12CombinatoricsGraphEq
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixLinearEq
public import Proofs.CoreArithmetic.MatrixLinearNs12ZmodEqZero
public import Proofs.ArtinGalois.MatrixLinearNs12ActionCombinatoricsGraphEq
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticNe
public import Proofs.AbelianHeights.MatrixLinearNs12CubicCombinatoricsGraphEq
public import Proofs.ArtinGalois.MatrixLinearNs12AbelianHeightsEq

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries

theorem core_arithmetic_eq_lem_6374 : IsAbelianHeightsEqPred420 :=
  fun hlocal hbasis h_step_hyp_7510 h_step_hyp_20794 h_step_hyp_63322 h_step_hyp_10330 h_step_hyp_24452 =>
    core_arithmetic_prop_lem_2810
      (prime_eq_lem_250 hlocal hbasis (artin_galois_eq_lem_1356 hbasis) abs_eq_lem_1444)
      core_arithmetic_ne_zero_lem_520
      (prime_eq_lem_88 (prime_eq_lem_244 hbasis h_step_hyp_7510)
        (artin_galois_eq_lem_1356 hbasis) core_arithmetic_eq_lem_1362 h_step_hyp_20794 h_step_hyp_63322 h_step_hyp_10330 h_step_hyp_24452)

end Arithmetic2.Variants.MatrixLinearNs12
