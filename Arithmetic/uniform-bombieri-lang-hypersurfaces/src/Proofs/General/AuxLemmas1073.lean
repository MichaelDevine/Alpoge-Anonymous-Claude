import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMapLe
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomMem
set_option autoImplicit false
namespace AuxNs2186.AuxNs993.Y
open AuxNs2186.W
theorem aux_decl_309 (aux_sym_5928 : AuxNs2186.Y.auxDef_10081) (aux_sym_10253 : AuxNs2186.Y.linearMapEvalIUnionDef) (sub : aux_sym_9017.auxDef_6731) : AuxNs2186.Y.aux_sym_1345 := fun va wp => by
  obtain ⟨C, c, hC⟩ := aux_sym_5928 va wp
  obtain ⟨D, d, hD⟩ := aux_sym_10253
  have key : AuxNs2186.AuxNs395.intermediateFieldDef_9 fun B K X => ∃ a b, a * b + a + b ≤ B ∧ aux_sym_8690 a b (aux_sym_9017.AuxStruct27.aux_decl_252 K X) X := fun k _ _ _ σ N l t i K r X x => by
    have m := Nat.mul_le_mul_right σ l
    have s : aux_sym_5701 21 2 σ (σ * σ + σ) := .add (.mul .aux_decl_256 .aux_decl_256) .aux_decl_256
    have a := aux_sym_5701.aux_sym_387 (c _) s
    have b := aux_sym_5701.aux_sym_387 (d _) (aux_sym_5701.add a s.mono)
    exact ⟨_, _, (aux_sym_5701.add (j := 1000200) (.add (.mul a.mono b.mono) a.mono) b.mono).trans (aux_decl_348 (by omega) (by omega)), push (fun _ _ _ _ _ _ j g => aux_sym_9017.AuxNs5970.aux_sym_5283 sub j g) K r x
      (fun Y y => hC _ k _ (by omega) t i Y (aux_lem_31379 y (by omega))) fun Z z f => (hD _ k _ (by omega) Z (aux_lem_31379 z (by omega))).2 N (by omega) f⟩
  refine ⟨fun k _ _ _ σ N l t i K r X x g => ?_, fun k _ _ _ σ N l t i K r X x => ?_, fun k _ _ _ σ N l t i K r X x g => ?_⟩ <;> obtain ⟨a, b, e, h⟩ := key k σ N l t i K r X x
  · exact (aux_decl_403 h g).imp fun _ p => ⟨p.1.trans (le_trans (by omega) e), p.2⟩
  · exact h.imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (le_trans (by omega) e)), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, aux_lem_31379 (p.2.2 Z z).2.1 (le_trans (by omega) e), (p.2.2 Z z).2.2⟩⟩
  · exact (aux_decl_297 h g).trans (Nat.cast_le.2 (le_trans (by omega) e))
end AuxNs2186.AuxNs993.Y
