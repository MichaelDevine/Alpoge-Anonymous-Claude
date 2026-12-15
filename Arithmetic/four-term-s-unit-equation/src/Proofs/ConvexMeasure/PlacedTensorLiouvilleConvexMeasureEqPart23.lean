module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart24

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

private theorem convex_measure_eq_lem_4400 (q : ℕ) (x : Fin (q + 1) → M.W) : arithmeticAction M.W (artinGaloisDef_50 K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [matrix_sum_iff_lem_12, artinGaloisDef_50]

private theorem matrix_det_ne_zero_lem_28 (q : ℕ) : artinGaloisDef_50 K (q + 1) 0 = artinGaloisDef_50 K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [Matrix.mul_apply, artinGaloisDef_50, trunc, eq_comm]

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem convex_measure_le_lem_3956 (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.matrixDef_556 g (q + 1) X ≤
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X 0) + 𝔟.matrixDef_556 g q fun i => X (i + 1) := by
  have lead : (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + 1)).map (artinGaloisDef_50 K (q + 1) 0) = 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) := by
    rw [matrix_det_ne_zero_lem_28, ← Sub.matrix_eq_lem_46, 𝔟.convex_measure_eq_lem_1282 hg (by omega), 𝔟.convex_measure_le_lem_962 hg]
  have IsCombinatoricsGraphLtPred14 := 𝔟.convex_measure_eq_of_det_lem_12 hg (q := q) (X := fun i => if i = 0 then ⊥ else X i) rfl
  simp only [Nat.add_one_ne_zero, ite_false] at IsCombinatoricsGraphLtPred14
  rw [← IsCombinatoricsGraphLtPred14, matrixDef_556, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (artinGaloisDef_50 K (q + 1) 0), matrixDef_556, inf_assoc]
  refine add_le_add (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone ((matrix_le_lem _ _ _).trans (inf_le_inf lead.le ?_)))
    (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (inf_le_inf_left _ fun x hx => (matrix_linear_iff_lem_502 _ x).2 fun i => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    rw [convex_measure_eq_lem_4400]
    exact (matrix_linear_iff_lem_502 _ x).1 hx 0
  · refine Fin.cases ?_ (fun i => (matrix_linear_iff_lem_502 _ x).1 hx.1 i.succ) i
    exact convex_measure_eq_lem_4400 q x ▸ hx.2

theorem convex_measure_prop_of_sum_lem_60 (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.matrixDef_556 g q X ≤ ∑ i : Fin q, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [det_ne_zero_lem_138]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.convex_measure_le_lem_3956 hg q X).trans (add_le_add_right (ih _) _)

theorem sum_eq_lem_618 : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) = 𝔟.artinGaloisDef_56 := by
  simpa [matrixDef_556, convex_measure_eq_lem_6178, 𝔟.convex_measure_eq_lem_3672 hg] using (𝔟.convex_measure_eq_of_det_lem_2 hg fun _ => ⊤).symm

theorem convex_measure_prop_of_sum_lem_52 (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.matrixDef_556 g q X = ∑ i : Fin q, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [det_ne_zero_lem_138]
  | succ q ih =>
    rcases hX 0 with h | h
    · rw [𝔟.convex_measure_eq_of_det_lem_12 hg h, Fin.sum_univ_succ, ih fun i => (hX (i + 1)).imp_right fun h' j hj =>
        h' (j + 1) (by omega)]
      simp [h, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
    · simp [matrixDef_556, h, convex_measure_eq_lem_6178, 𝔟.convex_measure_eq_lem_3672 hg, 𝔟.sum_eq_lem_618 hg]

theorem sum_le_lem_180 (z : M.F) (q : ℕ) : 𝔟.matrixMatrixDef_154 g z q ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z * q := by
  have const : ∀ (y : M.F) a, (MatrixLinearNs1896.const (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))).integrableMatrixMatrixDef g q y a =
      ∑ i : Fin q, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ y.step (a - (i : ℕ))) := fun y a => by
    rw [integrableMatrixMatrixDef, matrixDef_556, convex_measure_eq_of_matrix_det_lem_18 _ hg, convex_measure_le_lem_648, sum_eq_lem_2432]
  rw [← convex_measure_eq_of_det_lem_10 hg, integral_eq_of_matrix_lem, integral_eq_of_matrix_lem]
  refine integral_mono (integrable_eq_of_matrix_lem _ g q z 0) (integrable_eq_of_matrix_lem _ g q z 0) fun a => ?_
  simp only [const]
  refine sub_le_sub (𝔟.convex_measure_prop_of_sum_lem_60 hg q fun i => z.step (a - i))
    (𝔟.convex_measure_prop_of_sum_lem_52 hg q (X := fun i => (0 : M.F).step (a - i)) fun i => ?_).ge
  rcases le_or_gt (a - i) 0 with h | h
  · exact .inr fun j hj => FilteredRingGrading.convex_measure_lt_lem_302 (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
  · exact .inl (FilteredRingGrading.convex_measure_le_lem_886 h)

theorem convex_measure_le_lem_3826 (z : M.F) : 𝔟.convex_measure_le_lem_46 g z ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z := by
  refine le_of_tendsto (𝔟.tendsto_eq_lem_204 hg z) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  exact (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.sum_le_lem_180 hg z q)

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
