import Proofs.CoreArithmetic.MilnorWoodCoreArithmetic2412
import Proofs.CoreArithmetic.PolynomialRingsNs966WittSubspaceWitt
import Proofs.CoreArithmetic.CurvesCoreArithmetic2590
import Proofs.CoreArithmetic.MatrixLinearNs110Sum50
import Proofs.CoreArithmetic.DivisorialModelsCoreArithmetic2590

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open MatrixLinearNs110 Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_516 (p : WittSubspaceNs1034) (s : CoreArithmeticNs908) (forms : InjValStruct) : IsComputableLePred4 := by
  have c := Curves.core_arithmetic_prop_lem_2590
  have h := (polynomial_rings_eq_lem_6386 p s artin_galois_eq_lem_5076 c.val_fld_2934 (c.val_fld_5142 CoreArithmeticNs1772 artin_galois_eq_lem_5076
    (witt_subspace_eq_lem_2218 CoreArithmeticNs1772 artin_galois_eq_lem_5076) c.val_fld_2934 (c.val_fld_3878 CoreArithmeticNs1772)
    (c.val_fld_2154 CoreArithmeticNs1772) c.val_fld_744) forms (G := DivisorialModels.linearRecurrenceDef_166)
    (Variants.PolynomialRingsNs966.CoreArithmeticNs1848.core_arithmetic_eq_lem_10502.1.abs_le_lem_2052 3) fun _ => le_rfl).1 DivisorialModels.schemes_curves_prop_lem_20.2.2.1
  have eq : coreArithmeticDef_2412 = jump^[11] DivisorialModels.linearRecurrenceDef_166 := by
    rw [coreArithmeticDef_2412, DivisorialModels.linearRecurrenceDef_166, V.MatrixLinearNs768.coreArithmeticDef_2614, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact CoreArithmeticNs676.core_arithmetic_eq_lem_13762.prime_eq_of_computable_lem_2 _ ih
  rw [IsComputableLePred4, eq]
  exact ⟨all _ DivisorialModels.schemes_curves_prop_lem_20.2.1 11, h _ fun _ => le_rfl⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs966
