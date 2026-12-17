import Proofs.General.AuxLemmas875
import Proofs.General.AuxLemmas964

namespace aux_sym_5167.aux_sym_7962

theorem aux_lem_16147 (s g n : ℕ) (pos : 0 < g) (le : g + n ≤ s) :
    numberFieldPlaceLaurentDef_9 g n s (1 / (s + 1)) (nestedBound_2 23 s + 4 * s) :=
  AuxNs3697.AuxNs157.aux_lem_220.1 g n s _ _ pos (pairHeightDiagonal.2 s g n pos le).1

end aux_sym_5167.aux_sym_7962
