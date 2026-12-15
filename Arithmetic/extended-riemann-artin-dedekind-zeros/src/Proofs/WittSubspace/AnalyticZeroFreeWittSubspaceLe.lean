module
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraph328
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart21
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open Polynomial
open scoped ENNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

theorem witt_subspace_le_of_matrix_lem_36 {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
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

theorem witt_subspace_eq_of_matrix_det_lem_4 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (p : ℤ × ℤ) (d : ℕ) :
    matrixDef_328 p.2 (-p.1) d = (p.2 * g 1 1 + p.1 * g 1 0) • matrixDef_328 (g 0 0) (g 0 1) d +
      (-(g 0 0 * p.1 + g 0 1 * p.2)) • matrixDef_328 (g 1 0) (g 1 1) d := by
  rw [Matrix.det_fin_two] at hg
  have e1 : p.2 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 0 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 0 := by
    linear_combination (-p.2) * hg
  have e2 : -p.1 = (p.2 * g 1 1 + p.1 * g 1 0) * g 0 1 + -(g 0 0 * p.1 + g 0 1 * p.2) * g 1 1 := by
    linear_combination p.1 * hg
  ext i j
  simp only [matrixDef_328, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · omega
  · linear_combination e1
  · linear_combination e2
  · ring

theorem padic_val_le_of_prime_coprime_lem_2 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.MatrixLinearNs2764 (primeDef p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) :
    ENNReal.ofReal (padicValInt ℓ (E.u v p) * (ConvexMeasureNs826.matrixLinearDef_900 (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1)) -
        ConvexMeasureNs826.matrixLinearDef_900 (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1)))) ≤
      (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))).map (matrixDef_770 p (d + 1)))
        ((A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))).map (matrixDef_770 p (d + 1))) := by
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  have h_step_hyp_20590 : E.toData2.MatrixLinearNs2764 (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hoff.1 ?_, fun w h => hoff.2 w ?_⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
      show ((p.1 : ℚ), (p.2 : ℚ)) = 0
      rw [h1, h2]
      rfl
    · simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, primeDef] at h ⊢
      linear_combination -h
  have hBc : (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1)).tensorLiouvilleDef_10 (matrixDef_328 (p.2 : ℚ) (-(p.1 : ℚ)) d) =
      IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d :=
    combinatorics_graph_eq_of_card_lem E.toData2 (α := (p.2 : ℚ)) (β := -(p.1 : ℚ)) h_step_hyp_20590 hcard
  have det_exists_lem_30 : MatrixLinearNs110.card_eq_lem_12 (matrixDef_770 p (d + 1)) (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1)) =
      MatrixLinearNs110.IsAbsExistsPred156 (matrixDef_328 p.2 (-p.1) d) (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d) := by
    simp only [MatrixLinearNs110.card_eq_lem_12, MatrixLinearNs110.IsAbsExistsPred156]
    rw [WittSubspaceNs838.matrix_linear_eq_lem_1740, matrix_linear_prop_lem_1500 hoff.1 d, WittSubspaceNs838.matrix_eq_lem_198, Int.cast_neg, ← hBc,
      CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_comm]
    rfl
  obtain ⟨s, hs⟩ := WittSubspaceNs838.matrix_eq_of_coprime_lem hp.symm.neg_right d
  have h_le_hyp_774 : A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_770 p (d + 1)) ⊥ =
      (A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d)).map (matrixDef_328 p.2 (-p.1) d) := by
    rw [← MatrixLinearNs110.core_arithmetic_eq_of_matrix_lem_190, det_exists_lem_30, MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_20 ℓ hs]
  have h_step_hyp_58752 : matrixDef_328 p.2 (-p.1) d = (p.2 * E.submoduleZmodDef_2 v 1 1 + p.1 * E.submoduleZmodDef_2 v 1 0) • matrixDef_328 (E.submoduleZmodDef_2 v 0 0) (E.submoduleZmodDef_2 v 0 1) d +
      (-E.u v p) • matrixDef_328 (E.submoduleZmodDef_2 v 1 0) (E.submoduleZmodDef_2 v 1 1) d := witt_subspace_eq_of_matrix_det_lem_4 (E.one v) p d
  have h_eq_hyp_7758 := (A.prop_fld_224 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d)).1
  have hX := A.prop_fld_224 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))
  have hY := A.prop_fld_224 ℓ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))
  have h1 : (A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d)).map (matrixDef_328 (E.submoduleZmodDef_2 v 0 0) (E.submoduleZmodDef_2 v 0 1) d) ≤
      A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1)) := by
    refine (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone ?_)
    have matrix_linear_eq_lem_8896 : ((E.submoduleZmodDef_2 v 0 0 : ℤ) : ℚ) = E.toData2.g v 0 0 := by rw [E.cast v]; rfl
    have h_eq_hyp_6922 : ((E.submoduleZmodDef_2 v 0 1 : ℤ) : ℚ) = E.toData2.g v 0 1 := by rw [E.cast v]; rfl
    rw [WittSubspaceNs838.matrix_eq_lem_198, combinatorics_graph_eq_lem_5366 E.toData2 (d + 1) v m d, matrix_linear_eq_lem_8896, h_eq_hyp_6922]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _
  have h2 : (A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d)).map (matrixDef_328 (E.submoduleZmodDef_2 v 1 0) (E.submoduleZmodDef_2 v 1 1) d) ≤
      A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1)) := by
    refine (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone ?_)
    rw [WittSubspaceNs838.matrix_eq_lem_198]
    exact combinatorics_graph_le_of_card_lem_12 E.toData2 hcard _ _
  have val_fld_1540 : (A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d)).map (matrixDef_328 (E.submoduleZmodDef_2 v 1 0) (E.submoduleZmodDef_2 v 1 1) d) ∈
      (A.pl ℓ).T.C (Fin (d + 1)) := (A.pl ℓ).T.matrix_mem_fld_2 _ _ h_eq_hyp_7758.1
  have hu0 : -E.u v p ≠ 0 := neg_ne_zero.2 (WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hoff v)
  have zmodDef_48 : padicValInt ℓ (-E.u v p) = padicValInt ℓ (E.u v p) := by simp [padicValInt]
  have h2' : (A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) d)).map
        ((-E.u v p) • matrixDef_328 (E.submoduleZmodDef_2 v 1 0) (E.submoduleZmodDef_2 v 1 1) d) ≤
      (A.pl ℓ).T.tensorPower (padicValInt ℓ (E.u v p)) (A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))) := by
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (-E.u v p) • matrixDef_328 (E.submoduleZmodDef_2 v 1 0) (E.submoduleZmodDef_2 v 1 1) d =
        ((-E.u v p) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) * matrixDef_328 (E.submoduleZmodDef_2 v 1 0) (E.submoduleZmodDef_2 v 1 1) d := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, A.coeffAbsSumDef ℓ _ val_fld_1540 _ hu0, zmodDef_48]
    exact (Closed2.submodule_abs_le_lem_32 _ val_fld_1540 hX.1.1).2 h2
  have hK : A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_770 p (d + 1)) ⊥ ≤
      A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1)) ⊔
        (A.pl ℓ).T.tensorPower (padicValInt ℓ (E.u v p)) (A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1))) := by
    rw [h_le_hyp_774, h_step_hyp_58752]
    exact (WittSubspaceNs806.matrix_sum_le_lem _ _ _).trans (sup_le_sup ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans h1) h2')
  have h_eq_hyp_1326 := witt_subspace_le_of_matrix_lem_36 hX.1 hY.1
    ((A.IsPolynomialRingsExistsPred102 ℓ).monotone (combinatorics_graph_le_of_card_lem_4 E.toData2 (by omega) v)) (matrixDef_770 p (d + 1)) (Nat.cast_nonneg _) hK
  rwa [hX.2, hY.2] at h_eq_hyp_1326

end AnalyticZeroFree
