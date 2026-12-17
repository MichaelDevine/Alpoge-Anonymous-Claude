module
public import Proofs.Computability.Computable26

@[expose] public section

namespace aux_sym_5167.AuxNs477.AuxNs306

namespace AuxNs6358

theorem aux_eq_lem_6777 (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

theorem computable_lem_185 (q : ℕ) : Primrec (auxDef_9730 q) := by
  have aux_sym_4200 : Primrec fun l : ℕ => (l + auxDef_716 q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate aux_sym_4200 (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [auxDef_9730, aux_eq_lem_6777]

theorem computable_lem_679 (q : ℕ) :
    Primrec fun l => 2 * (8 * (auxDef_9730 q l + 1) ^ 2 * (l + (auxDef_8804 q + 2))) := by
  have hsucc : Primrec fun l => auxDef_9730 q l + 1 :=
    Primrec.nat_add.comp (computable_lem_185 q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (auxDef_8804 q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

theorem computable_lem_432 (q : ℕ) : Primrec (auxDef_9187 q) := by
  have h_step_835 : Primrec fun l => 2 * auxDef_9730 q l :=
    Primrec.nat_mul.comp (.const 2) (computable_lem_185 q)
  have aux_sym_5024 : Primrec₂ fun (_ : ℕ) (N : ℕ) => (N + 1) * N :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.right (Primrec₂.const 1)) Primrec₂.right
  exact (Primrec.nat_iterate h_step_835 (computable_lem_679 q) aux_sym_5024).of_eq fun l => rfl

end AuxNs6358

open AuxNs6358 in
theorem aux_lem_9320 : AuxNs6358 :=
  fun q => ⟨(computable_lem_185 q).to_comp, (computable_lem_432 q).to_comp⟩

end aux_sym_5167.AuxNs477.AuxNs306
