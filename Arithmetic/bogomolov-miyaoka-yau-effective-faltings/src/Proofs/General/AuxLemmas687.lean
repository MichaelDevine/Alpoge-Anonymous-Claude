import Proofs.General.AuxLemmas930
import Proofs.General.AuxLemmas882
import Proofs.General.AuxLemmas899
import Proofs.General.AuxLemmas742

namespace aux_sym_5167.aux_sym_7962
open AuxNs3968.AuxNs204 (aux_decl_89)

theorem Field.aux_sym_8699 : Field.aux_sym_956 :=
  Field.aux_lem_23993 (Field.aux_sym_7389.top aux_decl_89 aux_sym_279.aux_lem_16388).1 (AuxNs1513.aux_sym_7389.aux_sym_2370 aux_decl_89)
    (AuxNs1513.aux_sym_7389.aux_sym_2005 aux_decl_89 (AuxNs1513.aux_sym_7389.aux_sym_2370 aux_decl_89))

theorem aux_lem_17383 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    numberFieldPlaceLaurentDef_14 g s (1 / (s + 1)) (nestedBound_2 22 s + 4 * s + 2 * s * ((4 * g + 2) ^ 4).factorial) :=
  (Field.aux_sym_7389.top aux_decl_89 aux_sym_279.aux_lem_16388).2 Field.aux_sym_8699 g s _ _ pos (by positivity)
    (div_le_one_of_le₀ (by linarith [s.cast_nonneg (α := ℝ)]) (by positivity)) (aux_decl_726 s g pos le)

end aux_sym_5167.aux_sym_7962
