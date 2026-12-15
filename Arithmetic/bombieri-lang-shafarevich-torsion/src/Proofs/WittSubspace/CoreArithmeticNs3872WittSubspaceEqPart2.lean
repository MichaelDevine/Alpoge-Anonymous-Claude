import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville

namespace WittSubspaceNs916

theorem witt_subspace_eq_lem_1120 {T : Closed2} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.matrix_linear_eq_lem_12718 X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.matrix_linear_eq_lem_12718 Y W,
    sup_comm X W, T.core_arithmetic_le_lem_3660 (le_sup_right : W ≤ Y ⊔ W) X]

end WittSubspaceNs916

theorem witt_subspace_le_lem_248 : WittSubspaceNs916 := by
  intro A ℓ a U U' ha
  have hY : A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') ≤ A.B.IsPolynomialRingsExistsPred102 ℓ U := (A.B.IsPolynomialRingsExistsPred102 ℓ).mono inf_le_left
  have hY' : A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') ≤ A.B.IsPolynomialRingsExistsPred102 ℓ U' := (A.B.IsPolynomialRingsExistsPred102 ℓ).mono inf_le_right
  have split := WittSubspaceNs916.witt_subspace_eq_lem_1120 hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o)
  rw [A.B.prime_ne_zero_fld ℓ a U ha, A.B.prime_ne_zero_fld ℓ a _ ha] at split
  have finite : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U)
      (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (ConvexMeasureNs826.matrix_le_lem_220 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (ConvexMeasureNs826.matrix_le_lem_220 _))] at real
  calc A.B.IsCoreArithmeticNePred24 ℓ a U U'
      ≤ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U)
          (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_3936 _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ConvexMeasureNs2062.rel U U' := by
        rw [ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, mul_sub]
        linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
