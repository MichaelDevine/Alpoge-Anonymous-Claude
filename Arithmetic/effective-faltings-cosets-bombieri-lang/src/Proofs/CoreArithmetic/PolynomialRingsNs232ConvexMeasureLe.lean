import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart7

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82

namespace CoreArithmeticNs1762

private theorem convex_measure_le_lem_356 (F : Type) [Field F] [NumberField F] (x : NumberField.RingOfIntegers F) (B : ℝ)
    (hB : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x ≤ B) : 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + B := by
  have h1 := Arithmetic2.WittSubspaceNs70.discr_abs_le_lem_18 F
  have h2 : 0 ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x := by
    unfold Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2
    exact Real.log_nonneg (le_max_left _ _)
  linarith

end CoreArithmeticNs1762

theorem coeff_eq_lem_794 : CoreArithmeticNs1762 := by
  intro d q δ A A' hA hF F _ _ hd G hG hsq B hB a b hb h0 hh
  apply hF F hd G hG hsq B hB a b hb h0
  exact le_trans (mul_le_mul_of_nonneg_right hA (CoreArithmeticNs1762.convex_measure_le_lem_356 F (G.coeff 0) B (hB 0))) hh

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
