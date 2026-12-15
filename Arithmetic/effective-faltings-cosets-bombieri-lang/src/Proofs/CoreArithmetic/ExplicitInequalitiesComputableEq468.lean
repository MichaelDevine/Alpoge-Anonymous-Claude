module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2574

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs1086

theorem computable_eq_lem_468 (a b : ℕ) : Computable fun j : ℕ => a * j + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computable_eq_lem_988 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun j => f j * g j :=
  Primrec.nat_mul.to_comp.comp hf hg

end CoreArithmeticNs1086

open CoreArithmeticNs1086 in
theorem computable_eq_lem_1276 : CoreArithmeticNs1086 := by
  intro K hK
  have hk : Computable fun j : ℕ => K (5 * j + 4) := hK.comp (computable_eq_lem_468 5 4)
  have core_arithmetic_eq_lem_1694 : Computable fun j : ℕ => K (5 * j + 4) * K (5 * j + 4) := computable_eq_lem_988 hk hk
  have h_le_hyp_14932 := computable_eq_lem_988 core_arithmetic_eq_lem_1694 core_arithmetic_eq_lem_1694
  have h := computable_eq_lem_988 (computable_eq_lem_988 (Computable.const 16) h_le_hyp_14932) (computable_eq_lem_468 10 11)
  refine h.of_eq fun j => ?_
  simp only [coreArithmeticDef_2574]
  ring

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
