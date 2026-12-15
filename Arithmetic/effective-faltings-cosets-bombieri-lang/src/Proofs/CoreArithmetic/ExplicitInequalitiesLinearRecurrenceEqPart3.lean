module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNat

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

private theorem linear_recurrence_eq_lem_46 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem core_arithmetic_eq_lem_6326 :
    Primrec fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_126 x.1 x.2.1 x.2.2 :=
  linear_recurrence_eq_lem_46.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

private theorem core_arithmetic_eq_lem_20984 :
    Primrec fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_198 x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 40)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 2))
          (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 4) core_arithmetic_eq_lem_6326))
    (Primrec.const 4)).of_eq fun _ => rfl

theorem core_arithmetic_eq_lem_5540 : IsComputableEqPred86 :=
  core_arithmetic_eq_lem_20984.to_comp

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
