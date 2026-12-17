module
public import Proofs.Computability.Computable88

@[expose] public section

namespace aux_sym_5167.AuxNs1607.AuxNs3439

namespace AuxNs1024

theorem computable_lem_455 : Primrec fun d : ℕ => d * d :=
  Primrec.nat_mul.comp Primrec.id Primrec.id

theorem computable_lem_613 :
    Primrec fun d : ℕ => 2 * (d * d) * ((d * d) * (d * d) + d * d + d) + d * d :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) computable_lem_455)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp computable_lem_455 computable_lem_455) computable_lem_455) Primrec.id))
    computable_lem_455

end AuxNs1024

open AuxNs1024 in
theorem aux_lem_3522 : AuxNs1024 :=
  Primrec.of_eq computable_lem_613 fun d => by unfold auxDef_7437; ring

end aux_sym_5167.AuxNs1607.AuxNs3439
