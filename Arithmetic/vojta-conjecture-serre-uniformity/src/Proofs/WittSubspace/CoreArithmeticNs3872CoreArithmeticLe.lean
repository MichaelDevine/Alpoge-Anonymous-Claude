import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs770
variable {T : Closed2}

theorem core_arithmetic_le_lem_3182 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.convex_measure_le_lem_2974 X (X ⊓ Y') _).trans ?_
  rw [T.prop_fld_2318, add_comm]
  exact add_le_add (T.convex_measure_le_lem_3536 X Y Y') le_rfl

theorem core_arithmetic_le_lem_880 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (matrix_linear_exists_of_matrix_lem_30 : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.core_arithmetic_eq_lem_17832 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.matrix_linear_eq_lem_12718, T.matrix_linear_eq_lem_12718, ← sup_sup_distrib_right, T.matrix_linear_eq_lem_12718,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.matrix_linear_eq_lem_12718, ← matrix_linear_exists_of_matrix_lem_30, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.convex_measure_le_lem_2076 le W)
  have det_eq_lem_342 := T.convex_measure_le_lem_2974 B (S ⊔ S') W
  rw [key, add_comm] at det_eq_lem_342
  exact (ENNReal.add_le_add_iff_right fin).1 det_eq_lem_342

end WittSubspaceNs770

open WittSubspaceNs770 in
theorem witt_subspace_eq_lem_2000 (hb : IsPrimeEqPred134) (h : CoreArithmeticNs2180) : WittSubspaceNs770 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.prime_ne_zero_fld ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ConvexMeasureNs826.matrixLinearDef_900 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ConvexMeasureNs826.matrix_le_lem_220 S)
  have matrix_linear_exists_of_matrix_lem_30 : (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ A.B.IsPolynomialRingsExistsPred102 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, ConvexMeasureNs826.convex_measure_eq_lem_6674]
  have val_fld_4778 : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.convex_measure_le_lem_3936 _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.convex_measure_le_lem_2974 (A.B.IsPolynomialRingsExistsPred102 ℓ V)
      ((A.B.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (core_arithmetic_le_lem_3182 _ _ _) (core_arithmetic_le_lem_880 ((A.B.IsPolynomialRingsExistsPred102 ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) matrix_linear_exists_of_matrix_lem_30)))
  rw [← hb A ℓ U U'] at bound
  unfold CoreArithmeticNs2482.IsCoreArithmeticNePred24 CoreArithmeticNs2482.matrixPrimeDef_8
  rw [← ENNReal.toReal_add (val_fld_4778 _ _) (val_fld_4778 _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨val_fld_4778 _ _, val_fld_4778 _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨val_fld_4778 _ _, val_fld_4778 _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
