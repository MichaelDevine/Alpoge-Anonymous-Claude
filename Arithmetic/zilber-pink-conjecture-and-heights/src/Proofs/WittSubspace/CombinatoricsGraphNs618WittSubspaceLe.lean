module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.WittSubspace.AnalyticZeroFreeWittSubspaceLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville
namespace WittSubspaceNs596

theorem witt_subspace_le_of_matrix_lem_24 {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.ConvexMeasureNs26 X) (hY : T.ConvexMeasureNs26 Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ ≤ Y ⊔ T.tensorPower q X) :
    ENNReal.ofReal (q * (T.artinGaloisDef_56 X - T.artinGaloisDef_56 Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [CoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_652 T.toCoreArithmeticNs3730 t hYX]
  refine le_trans ?_ (CoreArithmeticNs3730.convex_measure_le_lem_3936 T.toCoreArithmeticNs3730 X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.artinGaloisDef_56 X) ≤ T.rel X (Y ⊔ T.tensorPower q X) + ENNReal.ofReal (q * T.artinGaloisDef_56 Y) := by
    rw [← WittSubspaceNs806.witt_subspace_eq_lem_1408 hX hYX hq, ← T.toCoreArithmeticNs3730.prop_fld_2318 Y (T.tensorPower q (T.o.pow ι)), hY.2.2 q hq, hY.convex_measure_eq_lem_4098 hq]
  have hrk : 0 ≤ q * T.artinGaloisDef_56 Y := mul_nonneg hq (by unfold Closed2.artinGaloisDef_56; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel


theorem witt_subspace_prop_of_matrix_prime_lem_8 {A : MatrixLinearNs110} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] (ℓ : Nat.Primes) (ev : Matrix κ ι ℤ) (l l' : Matrix ι ι' ℤ) (u : ℤ) (hu : u ≠ 0)
    (s : Matrix ι' ι ℤ) (hs : s * (l - u • l') = 1) {S S' : A.M.Sub ι}
    (K : A.M.Sub ι') (val_fld_6544 : S ≤ S') (h_step_hyp_6472 : MatrixLinearNs110.IsAbsExistsPred156 ev S = MatrixLinearNs110.IsAbsExistsPred156 ev S')
    (det_exists_lem_30 : MatrixLinearNs110.card_eq_lem_12 ev S' = MatrixLinearNs110.IsAbsExistsPred156 (l - u • l') K) (hl : MatrixLinearNs110.IsAbsExistsPred156 l K ≤ S) (hl' : MatrixLinearNs110.IsAbsExistsPred156 l' K ≤ S') :
    A.matrixMatrixPrimeDef ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 S' - ConvexMeasureNs826.matrixLinearDef_900 S) ≤ A.matrixMatrixPrimeDef ℓ ev S := by
  have hX := A.prop_fld_224 ℓ S'
  have hY := A.prop_fld_224 ℓ S
  have hK0 := (A.prop_fld_224 ℓ K).1
  have hYX : A.IsPolynomialRingsExistsPred102 ℓ S ≤ A.IsPolynomialRingsExistsPred102 ℓ S' := (A.IsPolynomialRingsExistsPred102 ℓ).monotone val_fld_6544
  have h_le_hyp_774 : A.IsPolynomialRingsExistsPred102 ℓ S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 ev ⊥ = (A.IsPolynomialRingsExistsPred102 ℓ K).map (l - u • l') := by
    rw [← MatrixLinearNs110.core_arithmetic_eq_of_matrix_lem_190, det_exists_lem_30, MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_20 ℓ hs]
  have h1 : (A.IsPolynomialRingsExistsPred102 ℓ K).map l ≤ A.IsPolynomialRingsExistsPred102 ℓ S := (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone hl)
  have h2 : (A.IsPolynomialRingsExistsPred102 ℓ K).map l' ≤ A.IsPolynomialRingsExistsPred102 ℓ S' := (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone hl')
  have val_fld_1540 : (A.IsPolynomialRingsExistsPred102 ℓ K).map l' ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.matrix_mem_fld_2 _ _ hK0.1
  have hu0 : -u ≠ 0 := neg_ne_zero.2 hu
  have zmodDef_48 : padicValInt ℓ (-u) = padicValInt ℓ u := by simp [padicValInt]
  have h2' : (A.IsPolynomialRingsExistsPred102 ℓ K).map ((-u) • l') ≤ (A.pl ℓ).T.tensorPower (padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ S') := by
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (-u) • l' = ((-u) • (1 : Matrix ι ι ℤ)) * l' := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, A.coeffAbsSumDef ℓ _ val_fld_1540 _ hu0, zmodDef_48]
    exact (Closed2.submodule_abs_le_lem_32 _ val_fld_1540 hX.1.1).2 h2
  have hsplit : l - u • l' = l + (-u) • l' := by rw [neg_smul, sub_eq_add_neg]
  have hK : A.IsPolynomialRingsExistsPred102 ℓ S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 ev ⊥ ≤ A.IsPolynomialRingsExistsPred102 ℓ S ⊔ (A.pl ℓ).T.tensorPower (padicValInt ℓ u) (A.IsPolynomialRingsExistsPred102 ℓ S') := by
    rw [h_le_hyp_774, hsplit]
    exact (WittSubspaceNs806.matrix_sum_le_lem _ _ _).trans (sup_le_sup h1 h2')
  have h_eq_hyp_1326 := witt_subspace_le_of_matrix_lem_24 hX.1 hY.1 hYX ev (Nat.cast_nonneg _) hK
  rw [hX.2, hY.2] at h_eq_hyp_1326
  have hB : (A.IsPolynomialRingsExistsPred102 ℓ S').map ev ≤ A.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 ℚ ev)) := by
    have := A.convex_measure_eq_of_matrix_lem_88 ℓ ev S'
    have e : S.map (matrixMatrixDef_262 ℚ ev) = S'.map (matrixMatrixDef_262 ℚ ev) := h_step_hyp_6472
    rw [e]; exact this
  have hm : (A.IsPolynomialRingsExistsPred102 ℓ S).map ev ≤ (A.IsPolynomialRingsExistsPred102 ℓ S').map ev := CoreArithmeticNs170.Sub.matrix_le_lem_6 ev hYX
  unfold MatrixLinearNs110.matrixMatrixPrimeDef
  have hS : S'.map (matrixMatrixDef_262 ℚ ev) = S.map (matrixMatrixDef_262 ℚ ev) := h_step_hyp_6472.symm
  rw [hS]
  have hch := CoreArithmeticNs3730.core_arithmetic_eq_lem_23622 (A.pl ℓ).T.toCoreArithmeticNs3730 (hm.trans hB) ((A.IsPolynomialRingsExistsPred102 ℓ S').map ev)
  rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
  rw [hch]
  have hq : ENNReal.ofReal ((padicValInt ℓ u : ℝ) * (ConvexMeasureNs826.matrixLinearDef_900 S' - ConvexMeasureNs826.matrixLinearDef_900 S)) =
      (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 S' - ConvexMeasureNs826.matrixLinearDef_900 S) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← hq]
  exact add_le_add_right h_eq_hyp_1326 _

end WittSubspaceNs596
end AnalyticZeroFree.Field
