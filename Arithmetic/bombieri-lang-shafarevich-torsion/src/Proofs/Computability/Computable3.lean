module
public import Proofs.Weierstrass.WeierstrassCoprimeComplex

@[expose] public section

namespace AuxNs3019

private theorem computable_lem_632 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_692 (a b : ℕ) : Computable fun n : ℕ => a * n + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem aux_lem_31166 : computableDef_63 := by
  intro C hC
  have aux_sym_10051 : Computable fun n : ℕ => C (4 * n + 5) := hC.comp (computable_lem_692 4 5)
  have h_step_40647 : Computable fun n : ℕ => 3 * C (4 * n + 5) + 14 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 3) aux_sym_10051)
      (Computable.const 14)
  have h_step_28714 : Computable fun n : ℕ => 3 ^ (3 * C (4 * n + 5) + 14) :=
    computable_lem_632.to_comp.comp (Computable.const 3) h_step_40647
  have h_step_32687 : Computable fun n : ℕ => (12 * n + 18) ^ 2 :=
    computable_lem_632.to_comp.comp (computable_lem_692 12 18) (Computable.const 2)
  exact Primrec.nat_mul.to_comp.comp h_step_28714 h_step_32687

end AuxNs3019
