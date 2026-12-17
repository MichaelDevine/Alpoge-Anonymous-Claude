import Proofs.NumberField.NumberFieldLogFinset5
import Proofs.General.AuxModule90
import Proofs.Finset.LogFinsetSumLe10
import Proofs.General.AuxLemmas1139
import Proofs.General.AuxLemmas1193
import Proofs.General.AuxLemmas1110
import Proofs.General.AuxModule89

namespace aux_sym_5167.AuxNs2861
open aux_sym_4157

def integerConstant_2 (n : ℕ) : ℕ := aux_sym_8097 3 (12 * n + 90)

def auxDef_9218 (d n : ℕ) : ℕ := aux_sym_8097 2 (2500 * 2 ^ d * (n + 2))

def sharpConstant_2 (d n : ℕ) : ℕ := aux_sym_8097 (100 * (d + 1)) (d + n)

theorem aux_lem_6070 (n : ℕ) : NaturalInequalityAtInternal (1 / (n + 1)) (integerConstant_2 n) := aux_lem_13727 n

theorem aux_lem_12522 (d n : ℕ) : aux_sym_6738 d (1 / (n + 1)) (auxDef_9218 d n) := aux_lem_8185 d n

theorem aux_lem_29608 (d n : ℕ) : SharpInequalityAtInternal d (1 / (n + 1)) (sharpConstant_2 d n) := aux_sym_10678.aux_lem_19537 d n

theorem computable_lem_152 : Primrec₂ aux_sym_8097 := by
  have e : ∀ h x, (fun y => 2 ^ y)^[h] x = aux_sym_8097 h x := fun h x => by
    induction h with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply', ih, aux_sym_8097]
  exact (Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) y => 2 ^ y) .fst .snd
    ((aux_sym_319.computable_lem_593 1).comp .snd).to₂).of_eq fun p => e p.1 p.2

theorem computable_lem_718 : Primrec integerConstant_2 :=
  computable_lem_152.comp (.const 3) (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 12) .id) (.const 90))

theorem computable_lem_219 : Primrec₂ auxDef_9218 :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => aux_sym_8097 2 (c * aux_sym_8097 1 d * (n + 2)) :=
    computable_lem_152.comp (.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c)
      (computable_lem_152.comp (.const 1) .fst)) (Primrec.nat_add.comp .snd (.const 2)))
  top 2500

theorem computable_lem_366 : Primrec₂ sharpConstant_2 :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => aux_sym_8097 (c * (d + 1)) (d + n) :=
    computable_lem_152.comp (Primrec.nat_mul.comp (.const c) (Primrec.succ.comp .fst)) Primrec.nat_add
  top 100

end aux_sym_5167.AuxNs2861
