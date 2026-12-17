import Proofs.General.DetLogCardLe
import Proofs.General.AuxLemmas1575
import Proofs.Matrix.MatrixFinrankComplex5

set_option autoImplicit false
namespace aux_sym_4729.AuxNs619
open aux_sym_6671

theorem exit (kf : K.auxDef_9620) (aux_sym_8261 : AuxNs4961.complexDef_350) (sg : auxDef_2420) {F : ℕ → ℕ} {S : aux_sym_10109} (f : aux_sym_4940 S) (g : AuxStruct114 F) (lc : aux_sym_7725.AuxNs488 F) (i : X.auxDef_8946 F S)
    (e : X.auxDef_12649 F S) : AuxNs4685.auxDef_6147 (aux_sym_8270 F) S := fun D U₀ R h => by
  have i := i D U₀ R h
  obtain ⟨-, _, _, ⟨s, -⟩, -⟩ := h
  exact (aux_lem_29536 kf aux_sym_8261 sg f g lc D U₀ _ (le_trans (AuxNs4961.aux_sym_7269 s.1) (g.le R)) i (e D R s)).imp fun _ p =>
    ⟨p.1.trans_eq (Function.iterate_succ_apply F 98 R).symm, p.2⟩
end aux_sym_4729.AuxNs619
