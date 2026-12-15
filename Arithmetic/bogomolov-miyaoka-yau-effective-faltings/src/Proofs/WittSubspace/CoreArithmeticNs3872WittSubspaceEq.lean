import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville Arithmetic2.AllDegreesForm

namespace WittSubspaceNs1124

private theorem witt_subspace_eq_lem_1120 {T : Closed2} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.matrix_linear_eq_lem_12718 B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.matrix_linear_eq_lem_12718, sup_comm B,
    T.core_arithmetic_le_lem_3660 le_sup_right]

private theorem witt_subspace_le_lem_504 {T : Closed2} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := witt_subspace_eq_lem_1120 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.convex_measure_eq_zero_lem_766 le_sup_left
  simpa only [zero, add_zero] using CoreArithmeticNs3746.core_arithmetic_le_lem_5900 B S S' (S' ⊔ W)

end WittSubspaceNs1124

open WittSubspaceNs1124 in
theorem witt_subspace_eq_lem_1974 (h : CoreArithmeticNs2180) : WittSubspaceNs1124 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.IsPolynomialRingsExistsPred102 ℓ U' ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U') := (A.B.IsPolynomialRingsExistsPred102 ℓ).monotone le_sup_right
  have h_le_hyp_8670 : A.B.IsPolynomialRingsExistsPred102 ℓ U ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U') := (A.B.IsPolynomialRingsExistsPred102 ℓ).monotone le_sup_left
  have key := witt_subspace_le_lem_504 (S := A.B.IsPolynomialRingsExistsPred102 ℓ U) le hc (ConvexMeasureNs826.matrix_le_lem_220 U') (A.B.prime_ne_zero_fld ℓ a (U ⊔ U') ha)
    (A.B.prime_ne_zero_fld ℓ a U' ha)
  have h_step_hyp_15744 : T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U')) (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have h_step_hyp_5468 : T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ U) (A.B.IsPolynomialRingsExistsPred102 ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.convex_measure_le_lem_2076 h_le_hyp_8670 _).trans (T.convex_measure_le_lem_3936 _ le_sup_right))
    exact (A.B.prime_ne_zero_fld ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h_step_hyp_5468, h_step_hyp_15744⟩),
    ENNReal.toReal_add h_step_hyp_5468 h_step_hyp_15744] at key
  rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  exact key

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
