module
public import Proofs.WittVector.WittMvpolyRingHom8
public import Proofs.WittVector.WittMvpolyPrime19

@[expose] public section

namespace aux_sym_5167.AuxNs477.AuxNs306

theorem aux_lem_5523 (hA : auxDef_2336) (hC : AuxNs6107)
    (h_step_32164 : ∀ q l : ℕ, wittMatrixPrimeDef_2 2 q (auxDef_8804 q) (auxDef_9730 q l) l)
    (h_step_36959 : ∀ S N : ℕ, mvpolyPrimeDef_10 S N ((fun N : ℕ => (N + 1) * N)^[S] N)) (q : ℕ) :
    auxDef_4770 q (auxDef_10092 q) (auxDef_9730 q) (auxDef_9187 q) := fun l =>
  hC q (auxDef_8804 q + 2) (auxDef_9730 q l) l (auxDef_9187 q l) (hA q (auxDef_8804 q) (auxDef_9730 q l) l (h_step_32164 q l))
    (h_step_36959 _ _)

end aux_sym_5167.AuxNs477.AuxNs306
