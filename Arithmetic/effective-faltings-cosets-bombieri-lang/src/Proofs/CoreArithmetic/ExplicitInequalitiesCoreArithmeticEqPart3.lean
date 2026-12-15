module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNat

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

namespace CoreArithmeticNs3476

theorem core_arithmetic_eq_of_computable_lem_40 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun p : ℕ × ℕ => T (p.1 + 1) p.2 :=
  hT.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd

theorem computable_prop_lem_160 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (linearRecurrenceDef_112 T) := by
  have hq : Computable fun p : ℕ × ℕ => 3 * p.1 :=
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst).to_comp
  exact Primrec.nat_mul.to_comp.comp hq (core_arithmetic_eq_of_computable_lem_40 hT)

theorem computable_prop_lem_102 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (linearRecurrenceDef_86 T) :=
  hT.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).to_comp
    (Computable.const 3)

end CoreArithmeticNs3476

open CoreArithmeticNs3476 in
theorem core_arithmetic_eq_lem_22090 : CoreArithmeticNs3476 := fun _ hT =>
  ⟨computable_prop_lem_160 hT, computable_prop_lem_102 hT⟩

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
