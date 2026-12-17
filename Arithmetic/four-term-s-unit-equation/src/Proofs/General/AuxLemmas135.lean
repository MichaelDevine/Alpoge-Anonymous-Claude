module

public import Proofs.Finset.FinsetCardSum32
import Proofs.Matrix.MatrixFinsetCard5
import Proofs.Finset.FinsetCardSum27

@[expose] public section

namespace aux_sym_4249.AuxNs385
variable [Val] {D i x x' w s : ℕ} {p : AuxNs841}
theorem aux_lem_1345 (h : aux_sym_5642 D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    auxDef_251 D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (AuxNs4452.aux_nonempty_lem_64 h).elim fun S => AuxNs4452.aux_lem_30785 S hx hs
theorem aux_lem_8234 (h : aux_sym_5642 D i p x w s) (hs : w ≤ s) : sumProdDef_10 D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (AuxNs4452.aux_nonempty_lem_64 h).elim fun S => AuxNs4452.aux_lem_32157 S hs

end aux_sym_4249.AuxNs385
