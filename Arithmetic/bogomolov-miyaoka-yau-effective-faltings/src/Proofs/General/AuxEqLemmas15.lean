import Proofs.General.AuxLemmas889
import Proofs.NumberField.NumberFieldMvpolyLog7
import Proofs.Computability.Computable59
import Proofs.Computability.ComputableEq2
import Proofs.Computability.Computable53

namespace aux_sym_5167.aux_sym_7962
open V.aux_sym_7037

theorem aux_eq_lem_10154 (n : ℕ) : nestedBound_2 (n + 1) = aux_sym_1727 (nestedBound_2 n) := Function.iterate_succ_apply' _ _ _

theorem pointHeightDiagonal : PointHeightDiagonal2 := by
  rw [PointHeightDiagonal2, aux_eq_lem_10154 21, aux_eq_lem_10154 20]
  exact ⟨aux_sym_1529 _ (aux_sym_1529 _ Cone.computable_lem_96), fun _ _ pos le =>
    AuxNs3968.aux_lem_803 aux_sym_279.aux_lem_16388 AuxNs3968.AuxNs93.aux_sym_10631 AuxNs3968.aux_lem_220.1 AuxNs3968.aux_sym_4531
      AuxNs3968.aux_lem_220.2.1 Cone.aux_lem_10134 (Cone.aux_lem_29980 _ fun _ => le_rfl) pos le⟩

theorem aux_decl_633 : auxDef_1243 := AuxNs3968.aux_lem_1834 aux_sym_279.aux_lem_16388 pointHeightDiagonal.2

end aux_sym_5167.aux_sym_7962
