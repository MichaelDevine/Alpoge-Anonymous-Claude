module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNat

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities

namespace CoreArithmeticNs2502

theorem core_arithmetic_eq_of_computable_lem {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_86 T x.1 :=
  hT.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
    (Primrec.const 1)).to_comp (Computable.const 3)

theorem core_arithmetic_eq_of_computable_lem_104 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => 8 * x.1 * (linearRecurrenceDef_86 T x.1 + 1) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst).to_comp
    (Computable.succ.comp (core_arithmetic_eq_of_computable_lem hT))

theorem core_arithmetic_eq_of_computable_lem_76 (hB : IsComputableEqPred86) {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => linearRecurrenceDef_198 x.1 x.2.1 (linearRecurrenceDef_86 T x.1) := by
  have hg : Computable fun x : ℕ × ℕ × ℕ => (x.1, x.2.1, linearRecurrenceDef_86 T x.1) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair (core_arithmetic_eq_of_computable_lem hT))
  exact Computable.of_eq (hB.comp hg) fun _ => rfl

end CoreArithmeticNs2502

open CoreArithmeticNs2502 in
theorem core_arithmetic_prop_lem_754 :
    ∀ (_ : CoreArithmeticNs590) (_ : IsComputableEqPred86), CoreArithmeticNs2502 := by
  intro hS hB T hT
  exact (hS.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    ((Computable.snd.comp Computable.snd).pair ((core_arithmetic_eq_of_computable_lem_104 hT).pair (core_arithmetic_eq_of_computable_lem_76 hB hT)))))).of_eq
    fun _ => rfl

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
