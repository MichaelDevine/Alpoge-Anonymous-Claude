module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Proofs.WittSubspace.AnalyticZeroFreeWittSubspaceLe

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

theorem padic_val_prime_le_of_coprime_lem {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.MatrixLinearNs2764 (primeDef p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.PolynomialRingsNs1248) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = ConvexMeasureNs826.matrixLinearDef_900 (E.matrix_linear_le_lem_2438 e e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.matrixMatrixPrimeDef ℓ (matrixDef_770 p e) (E.polynomialRingsDef_1168 e) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have key : ∀ m : Multiset (Fin k), ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = ConvexMeasureNs826.matrixLinearDef_900 (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (d + 1)) ∧
      E.polynomialRingsDef_1168 (d + 1) ≤ IsCardNatDegLePred E.toData2 (d + 1) m (d + 1) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))).map (matrixDef_770 p (d + 1)))
          ((A.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (d + 1))).map (matrixDef_770 p (d + 1))) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      refine ⟨0, fun _ => le_rfl, ?_, ?_, fun ℓ => ?_⟩
      · simp [card_le_lem_1102]
      · rw [card_le_lem_1102]
      · simp
    | cons v m ih =>
      obtain ⟨c, hc0, hcs, hle, hrel⟩ := ih
      have matrix_linear_le_lem_662 : IsCardNatDegLePred E.toData2 (d + 1) m (d + 1) ≤ IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1) :=
        combinatorics_graph_le_of_card_lem_4 E.toData2 (by omega) v
      have hlg := ConvexMeasureNs826.core_arithmetic_le_lem_1328 matrix_linear_le_lem_662
      set Δ : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (IsCardNatDegLePred E.toData2 (d + 1) (v ::ₘ m) (d + 1)) -
        ConvexMeasureNs826.matrixLinearDef_900 (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1)) with hΔ
      have h_le_hyp_10234 : 0 ≤ Δ := by rw [hΔ]; linarith
      refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, hle.trans matrix_linear_le_lem_662, fun ℓ => ?_⟩
      · show 0 ≤ c w + (if w = v then Δ else 0)
        split_ifs <;> linarith [hc0 w]
      · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ v)), hΔ]
        ring
      · have core_arithmetic_exists_lem_630 := padic_val_le_of_prime_coprime_lem_2 E hp hoff ℓ d v m
        have hb01 := ((A.IsPolynomialRingsExistsPred102 ℓ).monotone matrix_linear_le_lem_662)
        have h_eq_hyp_3498 := ((A.IsPolynomialRingsExistsPred102 ℓ).monotone hle)
        have hsplit := CoreArithmeticNs3730.core_arithmetic_eq_lem_23622 (A.pl ℓ).T.toCoreArithmeticNs3730
          (CoreArithmeticNs170.Sub.matrix_le_lem_6 (matrixDef_770 p (d + 1)) (h_eq_hyp_3498.trans hb01))
          ((A.IsPolynomialRingsExistsPred102 ℓ (IsCardNatDegLePred E.toData2 (d + 1) m (d + 1))).map (matrixDef_770 p (d + 1)))
        rw [sup_eq_left.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hb01), sup_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_eq_hyp_3498),
          inf_eq_right.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hb01), inf_eq_left.2 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_eq_hyp_3498)] at hsplit
        rw [hsplit]
        have hsum : ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * (c w + if w = v then Δ else 0) =
            (padicValInt ℓ (E.u v p) : ℝ) * Δ + ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * c w := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
            Finset.mem_univ, ite_true]
          ring
        rw [hsum]
        exact ENNReal.ofReal_add_le.trans (add_le_add core_arithmetic_exists_lem_630 (hrel ℓ))
  obtain ⟨c, hc0, hcs, -, hrel⟩ := key (combinatoricsGraphDef_600 E.toData2)
  rw [card_eq_lem_82 E.toData2 (by omega)] at hcs hrel
  refine ⟨c, hc0, hcs, fun ℓ => (hrel ℓ).trans ?_⟩
  unfold MatrixLinearNs110.matrixMatrixPrimeDef
  apply CoreArithmeticNs3730.convex_measure_le_lem_2076 (A.pl ℓ).T.toCoreArithmeticNs3730
  calc (A.IsPolynomialRingsExistsPred102 ℓ (E.matrix_linear_le_lem_2438 (d + 1) (d + 1))).map (matrixDef_770 p (d + 1))
      ≤ A.IsPolynomialRingsExistsPred102 ℓ ((E.matrix_linear_le_lem_2438 (d + 1) (d + 1)).map (matrixMatrixDef_262 ℚ (matrixDef_770 p (d + 1)))) := A.convex_measure_eq_of_matrix_lem_88 ℓ _ _
    _ = A.IsPolynomialRingsExistsPred102 ℓ ((E.polynomialRingsDef_1168 (d + 1)).map (matrixMatrixDef_262 ℚ (matrixDef_770 p (d + 1)))) := by
      rw [WittSubspaceNs838.matrix_linear_eq_lem_1740, ← E.matrix_linear_eq_lem_7538 (d + 1) hoff.1, E.matrix_le_lem_62 (d + 1) hoff]

end AnalyticZeroFree
