import Proofs.Galois.GaloisIntermediateFieldNumberField17

set_option autoImplicit false

namespace aux_sym_4033.aux_sym_7037
namespace AuxNs195

theorem aux_sym_9569 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem aux_sym_111 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ (f := fun n ih : ℕ => (n + 1) * ih) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg ((n + 1) * ·) ih).trans (Nat.factorial_succ n).symm

end AuxNs195

theorem aux_lem_28129 : computableDef_20 := fun _ _ =>
  ⟨fun hf hg => ⟨Primrec.nat_add.comp hf hg, Primrec.nat_mul.comp hf hg, AuxNs195.aux_sym_9569.comp hf hg, AuxNs195.aux_sym_111.comp hf⟩,
    fun hf hg => ⟨Primrec.nat_add.to_comp.comp hf hg, Primrec.nat_mul.to_comp.comp hf hg, AuxNs195.aux_sym_9569.to_comp.comp hf hg,
      AuxNs195.aux_sym_111.to_comp.comp hf⟩⟩

end aux_sym_4033.aux_sym_7037
