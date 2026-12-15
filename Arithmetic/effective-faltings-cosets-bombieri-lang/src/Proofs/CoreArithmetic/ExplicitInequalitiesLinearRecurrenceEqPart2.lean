module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNat

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

namespace CoreArithmeticNs590

variable {α : Type*} [Primcodable α] {f g h : α → ℕ}

theorem linear_recurrence_eq_lem_46 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem core_arithmetic_eq_lem_5566 (n : ℕ) :
    (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq core_arithmetic_eq_lem_5566

theorem core_arithmetic_eq_lem_4100 (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => discrNatDegAbsDef (f a) (g a) :=
  Primrec.nat_mul.comp (computable_abs_eq_lem_10.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
    (linear_recurrence_eq_lem_46.comp (Primrec.succ.comp (Primrec.nat_mul.comp hf hg)) (Primrec.nat_mul.comp (Primrec.const 2) hf))

theorem core_arithmetic_eq_lem_22896 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => coreArithmeticDef_1260 (f a) (g a) (h a) :=
  linear_recurrence_eq_lem_46.comp (Primrec.nat_mul.comp (core_arithmetic_eq_lem_4100 hf hg) hg) hh

theorem core_arithmetic_eq_lem_19884 (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => coreArithmeticDef_2496 (f a) (g a) :=
  linear_recurrence_eq_lem_46.comp (Primrec.succ.comp hf) (linear_recurrence_eq_lem_46.comp (Primrec.succ.comp hf) hg)

theorem core_arithmetic_eq_lem_25752 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => coreArithmeticDef_128 (f a) (g a) (h a) :=
  Primrec.nat_mul.comp
    (core_arithmetic_eq_lem_19884 (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hf) hh))
    (Primrec.nat_mul.comp (Primrec.succ.comp hf) (Primrec.succ.comp hg))

end CoreArithmeticNs590

open CoreArithmeticNs590 in
theorem core_arithmetic_eq_lem_20636 : CoreArithmeticNs590 := by
  have hr : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hH : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hK₂ := Primrec.nat_mul.comp (core_arithmetic_eq_lem_22896 hr hH (Primrec.const 2)) (core_arithmetic_eq_lem_19884 hr (Primrec.const 100))
  have hK := Primrec.nat_mul.comp (core_arithmetic_eq_lem_22896 hr hH hk) (core_arithmetic_eq_lem_19884 hr (Primrec.const 100))
  have h := Primrec.nat_add.comp
    (Primrec.nat_add.comp hr (Primrec.nat_mul.comp (core_arithmetic_eq_lem_25752 hr hH hN)
      (Primrec.nat_add.comp hC (Primrec.nat_mul.comp (Primrec.const 5) hK₂))))
    (Primrec.nat_mul.comp (Primrec.const 5) hK)
  exact (h.of_eq fun _ => rfl).to_comp

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
