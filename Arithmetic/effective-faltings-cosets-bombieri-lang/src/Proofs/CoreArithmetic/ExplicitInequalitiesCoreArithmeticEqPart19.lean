module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

private theorem core_arithmetic_eq_lem_2946 :
    Primrec fun p : ℕ × ℕ × ℕ => coreArithmeticDef_772 p.1 p.2.1 p.2.2 := by
  unfold coreArithmeticDef_772
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hκ : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hC : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have h4 : Primrec fun p : ℕ × ℕ × ℕ => 4 * p.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) hκ
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hk h4) hC) (Primrec.const 8)

theorem core_arithmetic_eq_lem_25784 : IsComputableEqPred116 :=
  core_arithmetic_eq_lem_2946.to_comp

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
