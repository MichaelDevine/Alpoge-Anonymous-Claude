module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.WittSubspace.AnalyticZeroFreePadicPrimeLe

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs726

open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

theorem core_arithmetic_eq_of_matrix_lem_112 {A : MatrixLinearNs110} (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {X Y Z : A.M.Sub ι} (hXY : X ≤ Y) (h_step_hyp_5020 : Y ≤ Z) :
    (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ Z).map t) ((A.IsPolynomialRingsExistsPred102 ℓ X).map t) =
      (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ Z).map t) ((A.IsPolynomialRingsExistsPred102 ℓ Y).map t) +
        (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ Y).map t) ((A.IsPolynomialRingsExistsPred102 ℓ X).map t) := by
  have hb01 := (A.IsPolynomialRingsExistsPred102 ℓ).monotone h_step_hyp_5020
  have h_eq_hyp_3498 := (A.IsPolynomialRingsExistsPred102 ℓ).monotone hXY
  have hsplit := CoreArithmeticNs3730.core_arithmetic_eq_lem_23622 (A.pl ℓ).T.toCoreArithmeticNs3730
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 t (h_eq_hyp_3498.trans hb01)) ((A.IsPolynomialRingsExistsPred102 ℓ Y).map t)
  rw [sup_eq_left.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hb01), sup_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_eq_hyp_3498),
    inf_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hb01), inf_eq_left.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_eq_hyp_3498)] at hsplit
  exact hsplit

theorem padic_val_le_of_prime_coprime_lem_4 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.MatrixLinearNs2764 (primeDef p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) (r : ℕ) :
    AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) m (d + 1) ≤
        AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1) ∧
      ENNReal.ofReal (padicValInt ℓ (E.u v p) *
          (ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) m (d + 1)))) ≤
        (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1))).map
            (matrixDef_770 p (d + 1)))
          ((A.IsPolynomialRingsExistsPred102 ℓ (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))).map (matrixDef_770 p (d + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hle, hrel⟩ := ih
    have hcons : m + Multiset.replicate (r + 1) v = v ::ₘ (m + Multiset.replicate r v) := by
      rw [Multiset.replicate_succ, Multiset.add_cons]
    rw [hcons]
    have matrix_linear_le_lem_662 : AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1) ≤
        AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1) :=
      AnalyticZeroFree.combinatorics_graph_le_of_card_lem_4 E.toData2 (by omega) v
    refine ⟨hle.trans matrix_linear_le_lem_662, ?_⟩
    have core_arithmetic_exists_lem_630 := AnalyticZeroFree.padic_val_le_of_prime_coprime_lem_2 E hp hoff ℓ d v (m + Multiset.replicate r v)
    rw [core_arithmetic_eq_of_matrix_lem_112 ℓ (matrixDef_770 p (d + 1)) hle matrix_linear_le_lem_662]
    have e1 : (padicValInt ℓ (E.u v p) : ℝ) *
        (ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
          ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))) =
        padicValInt ℓ (E.u v p) *
          (ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
            ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1))) +
        padicValInt ℓ (E.u v p) *
          (ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            ConvexMeasureNs826.matrixLinearDef_900 (AnalyticZeroFree.IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))) := by ring
    rw [e1]
    exact ENNReal.ofReal_add_le.trans (add_le_add core_arithmetic_exists_lem_630 hrel)

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs726
