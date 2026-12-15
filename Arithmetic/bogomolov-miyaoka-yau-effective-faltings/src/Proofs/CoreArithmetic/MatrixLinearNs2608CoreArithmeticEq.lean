import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem core_arithmetic_eq_lem_3394 : IsMatrixLinearEqPred922 := by
  intro PolynomialRingsNs712 K L Ω F _ _ _ _ _ _ t ht X b S M hP β n q
  have cl := PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨f2, v1, v2, matrix_linear_le_lem_2040⟩ := K.complex_analytic_eq_lem_98 L Ω F t ht X b S M hP β
  have go := fun h => (K.val_fld_974 L Ω F t ht X b S M hP β h).2
  generalize M.gen X β = g at *
  have matrixLinearDef_936 : g ≠ 0 := fun h => by simp [h, ComplexAnalyticNs64.val_le_lem_110] at v1
  have e : ∀ i, q * g ^ n = q / X.D (M.z i) ^ n * (g / X.D (M.z i) ^ (-1 : ℤ)) ^ n := fun i => by
    have := zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have polynomial_rings_eq_lem_2610 : ∀ i, M.val_le_lem_110 X (-1) i g = 1 → M.v i (q * g ^ n) = M.val_le_lem_110 X n i q := fun i h => by
    rw [e i, map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one, ComplexAnalyticNs64.val_le_lem_110]
  have s0 := ((K.skel L S).2.2.1 β).1
  have u0 := div_ne_zero (show M.norm_le_lem_972 X (-1) g β.1 ≠ 0 from (hP.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 v1.le).1 v1) s0
  refine ⟨polynomial_rings_eq_lem_2610 _ v1, polynomial_rings_eq_lem_2610 _ v2, fun q0 x hx => ?_, _, zpow_ne_zero n u0, ?_, fun h => ?_, fun h => ?_⟩
  · rw [cl.val_eq_lem_308 _ _ _ _ _ q0 (zpow_ne_zero _ matrixLinearDef_936), x.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 matrixLinearDef_936, f2 x hx]
  · rw [β.2.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 u0, matrix_linear_le_lem_2040, mul_zero]
  · rw [β.2.val_lt_lem_6 cl u0 matrix_linear_le_lem_2040, β.2.matrix_linear_eq_lem_226 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 (c := 1) (by simpa using go h),
      one_zpow]
  · rw [e β.1, hP.zmod_le_lem_74 _ _ _ h (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]), hP.toCoreArithmeticNs1792.abs_eq_lem_188 v1,
      mul_assoc, ← mul_zpow, mul_div_cancel₀ _ s0]
    rfl

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
