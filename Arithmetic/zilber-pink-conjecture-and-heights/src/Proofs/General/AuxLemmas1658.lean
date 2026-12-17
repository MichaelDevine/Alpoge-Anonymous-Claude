import Proofs.Matrix.MatrixSubmodule7
import Proofs.General.AuxLemmas1626
import Proofs.General.AuxLemmas1679

set_option autoImplicit false
namespace aux_sym_4729.AuxNs301
open aux_sym_6671 J
theorem aux_lem_18139 {F : ℕ → ℕ} {S : aux_sym_10109} (ty : aux_sym_2639.finrankSubmoduleLinearMapDef_2) (el : aux_sym_2639.auxDef_3471) (aux_sym_1539 : E.auxDef_6171) (aux_sym_5655 : aux_sym_6671.F.AuxNs5713) (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (ul : aux_sym_2639.auxDef_11254)
    (aux_sym_4243 : aux_sym_2639.auxDef_5943) (fr : auxDef_595) (g : AuxStruct114 F) (aux_sym_7587 : J.auxDef_2202 F) (aux_sym_9322 : aux_sym_10454 F) (ws : X.aux_sym_10315 F S) : auxDef_6522 (aux_sym_8270 (aux_sym_8270 F)) := fun D D' R c c' => by
  obtain ⟨n, l, h⟩ := aux_sym_216 ty el aux_sym_1539 aux_sym_5655 aux_sym_1524 cn ul aux_sym_4243 fr g aux_sym_7587 c.aux_sym_6542 (aux_sym_9322 D R _ (aux_sym_822 c) le_rfl).1 (aux_sym_9322 D' R _ (aux_sym_822 c') le_rfl).1
    fun n R' a b d => (ws D n R' (c.mono ((aux_le_lem_12 g R).trans a)) b d).aux_sym_5344
  exact ⟨n, l.trans ((aux_sym_3809 g R 2 99).trans (aux_le_lem_7285 (aux_lem_10807 g) R)), fun j R' a b => (h j _ (g.mono a) (b.trans (aux_le_lem_12 g R'))).up
    (((aux_lem_10807 g).mono (aux_le_lem_7285 g R')).trans (aux_sym_3809 (aux_lem_10807 g) R' 2 99))⟩
end aux_sym_4729.AuxNs301
