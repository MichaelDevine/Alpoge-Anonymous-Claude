module
public import Proofs.AbelianHeights.CorollariesAbelianHeights428

@[expose] public section

namespace Corollaries

private theorem core_arithmetic_eq_lem_18792 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem core_arithmetic_eq_of_computable_lem_94 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computable_eq_lem_1236 : IsComputableEqPred50 := by
  intro C hC
  have prop_fld_2190 : Computable fun n : ℕ => C (4 * n + 5) := hC.comp (core_arithmetic_eq_of_computable_lem_94 4 5)
  have h_computable_hyp_72 : Computable fun n : ℕ => 3 * C (4 * n + 5) + 14 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 3) prop_fld_2190)
      (Computable.const 14)
  have h_computable_hyp_52 : Computable fun n : ℕ => 3 ^ (3 * C (4 * n + 5) + 14) :=
    core_arithmetic_eq_lem_18792.to_comp.comp (Computable.const 3) h_computable_hyp_72
  have h_computable_hyp_56 : Computable fun n : ℕ => (12 * n + 18) ^ 2 :=
    core_arithmetic_eq_lem_18792.to_comp.comp (core_arithmetic_eq_of_computable_lem_94 12 18) (Computable.const 2)
  exact Primrec.nat_mul.to_comp.comp h_computable_hyp_52 h_computable_hyp_56

end Corollaries
