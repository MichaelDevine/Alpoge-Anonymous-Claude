module
public import Proofs.Polynomial.PolyComputableCoeff

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

namespace AuxNs1122

variable {α : Type*} [Primcodable α] {f g h : α → ℕ}

theorem computable_lem_48 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem aux_eq_lem_3693 (n : ℕ) :
    (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem computable_lem_722 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq aux_eq_lem_3693

theorem computable_lem_134 (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => aux_sym_8815 (f a) (g a) :=
  Primrec.nat_mul.comp (computable_lem_722.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
    (computable_lem_48.comp (Primrec.succ.comp (Primrec.nat_mul.comp hf hg)) (Primrec.nat_mul.comp (Primrec.const 2) hf))

theorem computable_lem_784 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => auxDef_6022 (f a) (g a) (h a) :=
  computable_lem_48.comp (Primrec.nat_mul.comp (computable_lem_134 hf hg) hg) hh

theorem computable_lem_676 (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => auxDef_12130 (f a) (g a) :=
  computable_lem_48.comp (Primrec.succ.comp hf) (computable_lem_48.comp (Primrec.succ.comp hf) hg)

theorem computable_lem_877 (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => auxDef_394 (f a) (g a) (h a) :=
  Primrec.nat_mul.comp
    (computable_lem_676 (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hf) hh))
    (Primrec.nat_mul.comp (Primrec.succ.comp hf) (Primrec.succ.comp hg))

end AuxNs1122

open AuxNs1122 in
theorem aux_lem_26729 : AuxNs1122 := by
  have hr : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hH : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hK₂ := Primrec.nat_mul.comp (computable_lem_784 hr hH (Primrec.const 2)) (computable_lem_676 hr (Primrec.const 100))
  have hK := Primrec.nat_mul.comp (computable_lem_784 hr hH hk) (computable_lem_676 hr (Primrec.const 100))
  have h := Primrec.nat_add.comp
    (Primrec.nat_add.comp hr (Primrec.nat_mul.comp (computable_lem_877 hr hH hN)
      (Primrec.nat_add.comp hC (Primrec.nat_mul.comp (Primrec.const 5) hK₂))))
    (Primrec.nat_mul.comp (Primrec.const 5) hK)
  exact (h.of_eq fun _ => rfl).to_comp

end aux_sym_5167.AuxNs6011.AuxNs3439
