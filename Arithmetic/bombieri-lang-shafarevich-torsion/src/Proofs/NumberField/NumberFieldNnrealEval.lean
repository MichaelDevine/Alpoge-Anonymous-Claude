import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

theorem aux_lem_23982 : auxDef_4610 := by
  intro aux_sym_2202 aux_sym_10077 A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := aux_sym_2202 K.S P (auxDef_5215 K dep z) E hP (((aux_sym_10077 K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.aux_sym_81 P).act.hom h).app Unit ((K.S.aux_sym_283 (auxDef_5215 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.aux_sym_283 (auxDef_5215 K dep z) (G.wt dep s t) P E).step b
    rw [← AuxStruct53.aux_sym_4406, ← AuxStruct53.aux_eq_lem_22, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.aux_sym_81 P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [AuxStruct26.Hom.aux_sym_1511, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.aux_sym_81 P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [AuxStruct26.Hom.aux_eq_lem_2067, ihx, ihy]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
