import Proofs.CoreArithmetic.Subspace2SkolemExplicit

namespace Arithmetic2.Roth.Subspace2

namespace CoreArithmeticNs754

variable {α : Type} [Primcodable α]

theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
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
  linear_recurrence_eq_lem_46.comp hf hg

theorem core_arithmetic_eq_lem_178 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a).factorial :=
  computable_abs_eq_lem_10.comp hf

theorem tower (h : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec fun a => AbcStatement.tower h (f a) := by
  induction h with
  | zero => exact hf.of_eq fun a => by rw [AbcStatement.tower]
  | succ h ih => exact (pow (Primrec.const 2) ih).of_eq fun a => by rw [AbcStatement.tower]

end CoreArithmeticNs754

open CoreArithmeticNs754 in
theorem core_arithmetic_eq_lem_21526 : Primrec₂ skolemExplicit := by
  have c : ∀ n : ℕ, Primrec fun _ : ℕ × ℕ => n := fun n => Primrec.const n
  have N : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have M : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have WittSubspaceWeightNs10 := add N (c 1)
  have MatrixLinearNs328 := add M (c 1)
  have F := core_arithmetic_eq_lem_178 N
  have PolynomialRingsNs1186 := add F (c 1)
  have P := core_arithmetic_eq_lem_178 (pow (mul (c 2) F) PolynomialRingsNs1186)
  have R := mul (mul (mul (pow N (c 2)) (pow MatrixLinearNs328 P)) (pow (mul (c 2) P) N))
    (mul F (pow (mul (pow N N) (pow MatrixLinearNs328 N)) N))
  have W := pow (c 2) (pow (c 2) (tower 4 (add (add (add N N) F) (c 440))))
  have S := add (add (add (c 1) (mul P MatrixLinearNs328)) (mul N R))
    (mul (mul WittSubspaceWeightNs10 (mul PolynomialRingsNs1186 (mul (c 2) (pow F (c 3))))) (add M (c 2)))
  have T := add (add (mul (mul WittSubspaceWeightNs10 (mul PolynomialRingsNs1186 W)) S) R) (c 1)
  have B := add (add (mul WittSubspaceWeightNs10 (mul P (add T (c 1)))) N) P
  exact Primrec₂.mk (B.of_eq fun p => by simp only [skolemExplicit])

theorem computable_eq_lem_334 : Computable₂ skolemExplicit :=
  core_arithmetic_eq_lem_21526.to_comp

end Arithmetic2.Roth.Subspace2
