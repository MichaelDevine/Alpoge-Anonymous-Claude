import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix73

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_5021
open aux_sym_4729.AuxNs924
variable {F G : Sc}
theorem aux_sym_378 (h : ∀ R, A 9 R ≤ F R) : aux_sym_556 F := fun _ _ _ _ _ _ _ => AuxNs187.aux_sym_3240 h
theorem aux_sym_6015 (h : aux_sym_10637 F G) : auxDef_2013 G := fun R σ _ _ b c => ⟨fun _ _ p u s => aux_sym_8288.mono ((aux_lem_29977 (by omega) R).trans (h.aux_sym_6807 R)) (AuxNs187.of_mvpoly_complex_lem_85 b c p u s),
  fun _ _ _ m x0 e => aux_sym_8505 (AuxNs187.aux_sym_7358 b c m x0 e) ((aux_sym_4729.K.aux_sym_4136 h.1 (by omega) R).trans (h.aux_sym_333 R 5))⟩
end aux_sym_4729.aux_sym_5021
