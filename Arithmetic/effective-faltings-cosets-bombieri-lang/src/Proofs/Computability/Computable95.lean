module
public import Proofs.MvPolynomial.MvpolyPolyComplex23

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs3439

def auxDef_2483 (N : ℕ) : ℕ := (N + 1) * N

theorem aux_le_lem_7078 (N : ℕ) : N ≤ auxDef_2483 N := by
  unfold auxDef_2483
  nlinarith

theorem aux_le_lem_3388 (S N : ℕ) : N ≤ auxDef_2483^[S] N := by
  induction S generalizing N with
  | zero => simp
  | succ S ih =>
    rw [Function.iterate_succ_apply]
    exact (aux_le_lem_7078 N).trans (ih _)

theorem aux_eq_lem_12494 (S N : ℕ) : auxDef_521 S N = auxDef_2483^[S] N := by
  induction S generalizing N with
  | zero => rfl
  | succ S ih =>
    rw [auxDef_521, ih, Function.iterate_succ_apply]
    exact max_eq_right ((aux_le_lem_7078 N).trans (aux_le_lem_3388 S _))

theorem aux_eq_lem_10921 (a n : ℕ) : (fun x => a * x)^[n] 1 = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem computable_lem_48 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun p => aux_eq_lem_10921 p.1 p.2

def auxDef_13721 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, (p.1 + 1) * p.2)

theorem aux_eq_lem_9188 (n : ℕ) : auxDef_13721^[n] (0, 1) = (n, n.factorial) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, auxDef_13721, Nat.factorial_succ]

theorem computable_lem_722 : Primrec Nat.factorial := by
  have aux_sym_5024 : Primrec auxDef_13721 :=
    Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  have h : Primrec fun n : ℕ => (auxDef_13721^[n] (0, 1)).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.const (0, 1)) (aux_sym_5024.comp Primrec.snd).to₂)
  exact h.of_eq fun n => by rw [aux_eq_lem_9188]

theorem aux_lem_9320 : AuxNs6358 := by
  refine ⟨?_, ?_, ?_⟩
  · have aux_sym_5024 : Primrec auxDef_2483 := Primrec.nat_mul.comp Primrec.succ Primrec.id
    have h : Primrec fun p : ℕ × ℕ => auxDef_2483^[p.1] p.2 :=
      Primrec.nat_iterate Primrec.fst Primrec.snd (aux_sym_5024.comp Primrec.snd).to₂
    exact (h.of_eq fun p => (aux_eq_lem_12494 p.1 p.2).symm).to₂.to_comp
  · have h : Primrec fun p : ℕ × ℕ => auxDef_5010 p.1 p.2 :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (computable_lem_48.comp (Primrec.const 2) Primrec.fst) (Primrec.succ.comp Primrec.fst))
        Primrec.snd
    exact h.to₂.to_comp
  · have hsum : Primrec fun a : ℕ × ℕ × ℕ => a.1 + a.2.1 :=
      Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have h : Primrec fun a : ℕ × ℕ × ℕ => auxDef_822 a.1 a.2.1 a.2.2 :=
      Primrec.nat_mul.comp (computable_lem_722.comp hsum) (computable_lem_48.comp (Primrec.snd.comp Primrec.snd) hsum)
    exact h.to_comp

end aux_sym_5167.aux_sym_10678.AuxNs3439
