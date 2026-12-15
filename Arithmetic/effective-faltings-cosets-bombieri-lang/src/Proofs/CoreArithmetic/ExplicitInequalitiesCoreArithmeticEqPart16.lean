module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2026
public import Mathlib.Computability.Primrec.Basic

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs2840

theorem core_arithmetic_eq_lem_22310 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem core_arithmetic_eq_lem_18490 : Primrec coreArithmeticDef_876 := by
  unfold coreArithmeticDef_876 coreArithmeticDef_434 coreArithmeticDef_2026
  have hsq : Primrec fun k : ℕ => (3600 * k) ^ 2 :=
    core_arithmetic_eq_lem_22310.comp (Primrec.nat_mul.comp (Primrec.const 3600) Primrec.id) (Primrec.const 2)
  have matrix_linear_eq_lem_5150 : Primrec fun k : ℕ => 27 * (48 * (3600 * k) ^ 2 + 101) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 27)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 48) hsq) (Primrec.const 101)))
      (Primrec.const 2)
  exact core_arithmetic_eq_lem_22310.comp (Primrec.const 2) matrix_linear_eq_lem_5150

end CoreArithmeticNs2840

open CoreArithmeticNs2840 in
public theorem core_arithmetic_eq_lem_10060 : CoreArithmeticNs2840 :=
  core_arithmetic_eq_lem_18490.to_comp

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
