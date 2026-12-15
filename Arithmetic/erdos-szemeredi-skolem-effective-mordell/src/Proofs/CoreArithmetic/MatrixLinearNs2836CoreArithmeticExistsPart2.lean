module
public import Proofs.PolynomialRings.PolynomialRingsNs806PolynomialRings614
public import Proofs.MatrixLinear.CoreArithmeticNs758SumEq2324

public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open Matrix Arithmetic2.MatrixLinearNs88 CoreArithmeticNs758 PolynomialRingsNs806

public theorem core_arithmetic_exists_lem_428 : MatrixDetStruct28 := by
  intro R K _ _ _ g F B _ _ _ π hg I
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := π.val_fld_2844
  have hX : (Matrix.of fun i a => polynomialRingsDef_614 π id (I i) a) =
      (Matrix.of fun b i => π.prop_fld_930.minor (Function.update π.base b (I i))).transpose *
        Matrix.diagonal fun a => Ring.inverse (π.mvpolyPolyIdealDef a) := by
    ext i a
    simp [polynomialRingsDef_614, Matrix.mul_diagonal, π.polynomial_rings_eq_lem_3164]
  have coreArithmeticDef_2274 := (deriv_sum_eq_lem_52 _ _ _ _ _ _ π.prop_fld_930 π.injective).2.2.2 I π.base
  rw [← core_arithmetic_eq_lem_15176] at coreArithmeticDef_2274
  have hw : ∏ a, Ring.inverse (π.mvpolyPolyIdealDef a) = (↑v⁻¹ : B) ^ n := by
    rw [Fin.prod_univ_succ]
    simp [ConvexMeasureNs1584.mvpolyPolyIdealDef, polynomialRingsDef_886, ← core_arithmetic_eq_lem_15176, Ring.inverse_unit]
  rw [hX, det_mul, det_transpose, det_diagonal, hw, ← π.polynomial_rings_eq_lem_3164]
  have hC : (Matrix.of fun b i => π.prop_fld_930.minor (Function.update π.base b (I i))).det =
      (v : B) ^ n * π.prop_fld_930.minor I := by
    rw [← v.isUnit.mul_left_inj, coreArithmeticDef_2274]
    ring
  rw [hC, mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
