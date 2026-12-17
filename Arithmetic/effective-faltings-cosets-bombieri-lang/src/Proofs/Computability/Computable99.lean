module
public import Proofs.Computability.PrimeLogComputable2
public import Mathlib.Computability.Primrec.Basic

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs4858

theorem computable_lem_767 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_lem_617 : Primrec auxDef_4102 := by
  unfold auxDef_4102 auxDef_2035 auxDef_9705
  have hsq : Primrec fun k : ℕ => (3600 * k) ^ 2 :=
    computable_lem_767.comp (Primrec.nat_mul.comp (Primrec.const 3600) Primrec.id) (Primrec.const 2)
  have aux_sym_4200 : Primrec fun k : ℕ => 27 * (48 * (3600 * k) ^ 2 + 101) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 27)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 48) hsq) (Primrec.const 101)))
      (Primrec.const 2)
  exact computable_lem_767.comp (Primrec.const 2) aux_sym_4200

end AuxNs4858

open AuxNs4858 in
public theorem aux_lem_13017 : AuxNs4858 :=
  computable_lem_617.to_comp

end aux_sym_5167.AuxNs3164.AuxNs3439
