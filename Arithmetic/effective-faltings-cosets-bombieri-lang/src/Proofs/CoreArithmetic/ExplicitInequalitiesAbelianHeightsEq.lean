module
public import Proofs.CoreArithmetic.ExplicitInequalitiesComputableEqPred64

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

private theorem abelian_heights_eq_lem_2534 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem abs_eq_lem_1426 (m n : ℕ) : AbcStatement.tower m n = (fun y : ℕ => 2 ^ y)^[m] n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem core_arithmetic_eq_lem_6576 : IsComputableEqPred64 := by
  have h : Primrec fun p : ℕ × ℕ => (fun y : ℕ => 2 ^ y)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (abelian_heights_eq_lem_2534.comp (Primrec.const 2) Primrec.snd).to₂
  have h₂ : Primrec₂ AbcStatement.tower := h.of_eq fun p => (abs_eq_lem_1426 p.1 p.2).symm
  exact h₂.to_comp

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
