module
public import Proofs.CoreArithmetic.ExplicitInequalitiesArtinGaloisNs2184

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

namespace CoreArithmeticNs534

theorem core_arithmetic_eq_lem_13692 : Primrec fun d : ℕ => d * d :=
  Primrec.nat_mul.comp Primrec.id Primrec.id

theorem core_arithmetic_eq_lem_18392 :
    Primrec fun d : ℕ => 2 * (d * d) * ((d * d) * (d * d) + d * d + d) + d * d :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) core_arithmetic_eq_lem_13692)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp core_arithmetic_eq_lem_13692 core_arithmetic_eq_lem_13692) core_arithmetic_eq_lem_13692) Primrec.id))
    core_arithmetic_eq_lem_13692

end CoreArithmeticNs534

open CoreArithmeticNs534 in
theorem core_arithmetic_eq_lem_2614 : CoreArithmeticNs534 :=
  Primrec.of_eq core_arithmetic_eq_lem_18392 fun d => by unfold coreArithmeticDef_1570; ring

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
