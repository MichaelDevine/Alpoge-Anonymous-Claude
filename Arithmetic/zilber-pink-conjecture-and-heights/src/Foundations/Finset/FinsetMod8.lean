module
public import Foundations.Finset.FinsetMod7
public import Foundations.Finset.FinsetList
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace aux_sym_10366
open Finset aux_sym_6343
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def aux_sym_3752 {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) :
    Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma aux_eq_lem_3867 {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    aux_sym_3752 ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by
  simp [aux_sym_3752]

def auxDef_290 {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H :=
  cond b (port p.1) p.2

end
end aux_sym_10366
