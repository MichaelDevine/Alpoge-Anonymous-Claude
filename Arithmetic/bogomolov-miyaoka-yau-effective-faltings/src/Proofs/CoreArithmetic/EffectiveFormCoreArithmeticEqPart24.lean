import Proofs.ArtinGalois.ArtinGaloisNs1674ArtinGaloisNe
import Proofs.CombinatoricsGraph.ArtinGaloisNs1674CardEq428

namespace Arithmetic2.EffectiveForm
open CoreArithmeticNs3662 ArtinGaloisNs1674

theorem core_arithmetic_eq_lem_15164 : IsMatrixLinearEqPred1920 := fun L _ _ _ _ _ _ =>
  { const := artin_galois_ne_zero_lem_704 L
    add := artin_galois_eq_zero_lem_986 L
    mul := artin_galois_ne_zero_lem_638 L
    inv := artin_galois_eq_zero_lem_162 L
    rank := finrank_lt_lem_24 L
    zeros := ncard_abs_le_lem_26 L
    ord := artin_galois_eq_zero_lem_256 L
    le := artin_galois_le_lem_2176 L
    list := card_mem_lem_46 L }

end Arithmetic2.EffectiveForm
