import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.CoreArithmetic.CoreArithmeticNs996MvpolyPoly182
set_option autoImplicit false

open CanonicalHeights.P.CoreArithmeticNs996 in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100 := by
  unfold CanonicalHeights.IsMatrixLinearLePred100 CanonicalHeights.absDef_436
  exact ⟨fun _ _ _ _ a b => mono (by omega) (by omega), fun _ _ => le _ _, fun _ _ _ h => computable_abs_exists_lem h (by omega), fun _ _ _ => val_mem_lem _ _ (by omega),
    fun _ a _ p => zmod_exists_lem_60 (by omega) p, fun j R a b => ⟨primeCardDef j R, complex_analytic_ne_zero_lem_6 (by omega) a b⟩⟩
