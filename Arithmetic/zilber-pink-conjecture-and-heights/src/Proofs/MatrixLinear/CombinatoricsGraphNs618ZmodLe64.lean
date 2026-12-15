module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart34

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem zmod_le_lem_64 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : ConvexMeasureNs836 x R) {q : ℕ}
    (hq : 2 * R ≤ q) :
    𝔟.matrixDef_630 (convexMeasureDef_306 u) x R ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 (convexMeasureDef_372 P (u : ZMod P), 1))) (A.primeDef_126 P x) + nat_deg_exists_lem P 𝔟 (u : ZMod P) q := by
  set v : ZMod P := (u : ZMod P) with core_arithmetic_eq_lem_15176
  have diff_det_eq_of_matrix_lem_6 : (convexMeasureDef_306 u).det ≠ 0 := by simp [convexMeasureDef_306, Matrix.det_fin_two]
  have hdet' : (matrixDef_26 (zmodZmodDef_76 P v)).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  obtain ⟨hfin, hrk, -, -⟩ := core_arithmetic_le_lem_3686 P h
  have hL : A.red P (matrixDef_52 x R) = matrixDef_52 (A.primeDef_126 P x) R := by
    unfold matrixDef_52
    rw [MatrixLinearNs110.witt_subspace_eq_lem_1636]
    congr 1
  have key : ∀ e, ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (convexMeasureDef_306 u) (2 * R) ⊓ matrixDef_52 x R) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (convexMeasureDef_306 u) (2 * R)) + ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) ⊓
        matrixDef_52 (A.primeDef_126 P x) R) - ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) e)) := by
    intro e
    have hj := prime_zmod_eq_lem_18 u (2 * R) e
    have h_step_hyp_15650 := zmod_eq_of_prime_lem_22 P u (2 * R) e
    have e1 := convex_measure_eq_of_matrix_lem_24 (matrixMatrixDef_86 (convexMeasureDef_306 u) (2 * R) e) (𝔟.b e) (matrixDef_52 x R)
    have h_step_hyp_26672 : A.red P (𝔟.b e ⊓ (matrixDef_52 x R).tensorLiouvilleDef_10 (matrixMatrixDef_86 (convexMeasureDef_306 u) (2 * R) e)) ≤
        A.red P (𝔟.b e) ⊓ (matrixDef_52 (A.primeDef_126 P x) R).tensorLiouvilleDef_10 (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) e) := by
      rw [hj, h_step_hyp_15650, ← hL]
      exact MatrixLinearNs110.witt_subspace_le_of_matrix_lem_26 P _ _ _
    have e2 : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e ⊓ (matrixDef_52 x R).tensorLiouvilleDef_10 (matrixMatrixDef_86 (convexMeasureDef_306 u) (2 * R) e)) ≤
        ConvexMeasureNs826.matrixLinearDef_900 (A.red P (𝔟.b e) ⊓ (matrixDef_52 (A.primeDef_126 P x) R).tensorLiouvilleDef_10 (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) e)) := by
      rw [← A.convex_measure_eq_lem_6836 P (𝔟.b e ⊓ (matrixDef_52 x R).tensorLiouvilleDef_10 (matrixMatrixDef_86 (convexMeasureDef_306 u) (2 * R) e))]
      exact ConvexMeasureNs826.core_arithmetic_le_lem_1328 h_step_hyp_26672
    have matrix_linear_eq_lem_9940 := convex_measure_eq_of_matrix_lem_24 (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) e) (A.red P (𝔟.b e)) (matrixDef_52 (A.primeDef_126 P x) R)
    have hsub : (A.red P (𝔟.b e)).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) e) ≤
        (coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) :=
      (le_iSup (fun e => (coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) e)) e).trans
        (convex_measure_le_of_zmod_lem_164 P h v (2 * R))
    have matrix_linear_eq_lem_662 : ConvexMeasureNs826.matrixLinearDef_900 ((A.red P (𝔟.b e)).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) e) ⊓ matrixDef_52 (A.primeDef_126 P x) R) ≤
        ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) ⊓ matrixDef_52 (A.primeDef_126 P x) R) :=
      ConvexMeasureNs826.core_arithmetic_le_lem_1328 (inf_le_inf_right _ hsub)
    have matrix_linear_eq_lem_8308 := A.convex_measure_eq_lem_6836 P (𝔟.b e)
    have hX := convex_measure_le_of_matrix_det_lem_16 𝔟 diff_det_eq_of_matrix_lem_6 (2 * R) e
    have hm := ConvexMeasureNs826.convex_measure_eq_lem_6674 ((𝔟.b e).map (matrixMatrixDef_86 (convexMeasureDef_306 u) (2 * R) e)) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (convexMeasureDef_306 u) (2 * R) ⊓ matrixDef_52 x R)
    have h7 : (𝔟.b e).map (matrixMatrixDef_86 (convexMeasureDef_306 u) (2 * R) e) ⊓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (convexMeasureDef_306 u) (2 * R) ⊓ matrixDef_52 x R) =
        (𝔟.b e).map (matrixMatrixDef_86 (convexMeasureDef_306 u) (2 * R) e) ⊓ matrixDef_52 x R := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have h_dvd_hyp_98 : ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.b e).map (matrixMatrixDef_86 (convexMeasureDef_306 u) (2 * R) e) ⊔ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (convexMeasureDef_306 u) (2 * R) ⊓ matrixDef_52 x R)) ≤
        ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (convexMeasureDef_306 u) (2 * R)) := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - ConvexMeasureNs826.matrixLinearDef_900 ((A.red P (𝔟.b e)).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) e))
    linarith
  have hlim := (tendsto_eq_of_zmod_lem_4 P 𝔟 v (2 * R)).const_sub
    (ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (convexMeasureDef_306 u) (2 * R)) + ConvexMeasureNs826.matrixLinearDef_900 ((coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (zmodZmodDef_76 P v)) (2 * R) ⊓
      matrixDef_52 (A.primeDef_126 P x) R))
  have matrix_eq_zero_lem_168 := ge_of_tendsto' hlim key
  have h_eq_hyp_4362 := MatrixLinearNs1896.convex_measure_eq_lem_3672 𝔟 diff_det_eq_of_matrix_lem_6 (2 * R)
  have hb := convex_measure_le_of_matrix_det_lem_10 hfin hdet' (MatrixLinearNs110.convex_measure_eq_lem_2164 P hx)
  have hz := matrix_det_ne_zero_of_prime_zmod_lem P v
  simp only [matrixMatrixDef_62] at hz
  rw [hz] at hb
  have hom : nat_deg_exists_lem P 𝔟 v (2 * R) ≤ nat_deg_exists_lem P 𝔟 v q := det_mono_ne_zero_lem P h v hq
  unfold MatrixLinearNs1896.matrixDef_630 at hb ⊢
  unfold nat_deg_exists_lem at hom
  rw [hrk] at hb
  push_cast at h_eq_hyp_4362 hom ⊢
  unfold nat_deg_exists_lem
  linarith

end AnalyticZeroFree
