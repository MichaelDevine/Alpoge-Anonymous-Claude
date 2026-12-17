import Proofs.Finset.FinsetSum21

namespace aux_sym_5167.AuxNs191.AuxNs380

namespace AuxNs1442

variable {α : Type} [Primcodable α]

theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem computable_lem_722 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

theorem mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

theorem pow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  computable_lem_48.comp hf hg

theorem aux_lem_357 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a).factorial :=
  computable_lem_722.comp hf

theorem aux_sym_8097 (h : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => aux_sym_4157.aux_sym_8097 h (f a) := by
  induction h with
  | zero => exact hf.of_eq fun a => by rw [aux_sym_4157.aux_sym_8097]
  | succ h ih => exact (pow (Primrec.const 2) ih).of_eq fun a => by rw [aux_sym_4157.aux_sym_8097]

end AuxNs1442

open AuxNs1442 in
theorem computable_lem_745 : Primrec₂ skolemExplicitInternal := by
  have c : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have N : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have M : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have aux_sym_10678 := add N (c 1)
  have aux_sym_1090 := add M (c 1)
  have F := aux_lem_357 N
  have aux_sym_5369 := add F (c 1)
  have P := aux_lem_357 (pow (mul (c 2) F) aux_sym_5369)
  have R := mul (mul (mul (pow N (c 2)) (pow aux_sym_1090 P)) (pow (mul (c 2) P) N))
    (mul F (pow (mul (pow N N) (pow aux_sym_1090 N)) N))
  have W := pow (c 2) (pow (c 2) (aux_sym_8097 4 (add (add (add N N) F) (c 440))))
  have S := add (add (add (c 1) (mul P aux_sym_1090)) (mul N R))
    (mul (mul aux_sym_10678 (mul aux_sym_5369 (mul (c 2) (pow F (c 3))))) (add M (c 2)))
  have T := add (add (mul (mul aux_sym_10678 (mul aux_sym_5369 W)) S) R) (c 1)
  have B := add (add (mul aux_sym_10678 (mul P (add T (c 1)))) N) P
  exact Primrec₂.mk (B.of_eq fun p => by simp only [skolemExplicitInternal])

theorem computable_skolemExplicit_internal : Computable₂ skolemExplicitInternal :=
  computable_lem_745.to_comp

end aux_sym_5167.AuxNs191.AuxNs380
