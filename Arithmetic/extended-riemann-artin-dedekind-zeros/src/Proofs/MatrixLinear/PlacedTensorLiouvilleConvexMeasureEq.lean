module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart44

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

private theorem convex_measure_eq_lem_4400 (q : ℕ) (x : Fin (q + 1) → M.W) :
    arithmeticAction M.W (artinGaloisDef_50 K (q + 1) 0) x = fun _ => x 0 := by
  funext u
  simp [matrix_sum_iff_lem_12, artinGaloisDef_50]
private theorem matrix_det_ne_zero_lem_28 (q : ℕ) : artinGaloisDef_50 K (q + 1) 0 = artinGaloisDef_50 K 1 0 * trunc K 1 (q + 1) := by
  ext u j
  simp [artinGaloisDef_50, trunc, Matrix.mul_apply, eq_comm]

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem convex_measure_le_lem_3956 (q : ℕ) (X : ℕ → M.Sub Unit) : 𝔟.matrixDef_556 g (q + 1) X ≤
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X 0) + 𝔟.matrixDef_556 g q fun i => X (i + 1) := by
  set Y : ℕ → M.Sub Unit := fun i => if i = 0 then ⊥ else X i
  have det_exists_lem_30 : 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + 1) ⊓ sum_eq_of_has_deriv_lem (fun i : Fin (q + 1) => X i) ⊓ (⊥ : M.Sub Unit).tensorLiouvilleDef_10 (artinGaloisDef_50 K (q + 1) 0) =
      𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + 1) ⊓ sum_eq_of_has_deriv_lem fun i : Fin (q + 1) => Y i := by
    refine Sub.ext fun x => ?_
    simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, convex_measure_eq_lem_4400, CoreArithmeticNs170.Sub.submodule_iff_lem_2, matrix_linear_iff_lem_502,
      Fin.forall_fin_succ, Y]
    aesop
  have hY : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + 1) ⊓ sum_eq_of_has_deriv_lem fun i : Fin (q + 1) => Y i) = 𝔟.matrixDef_556 g q fun i => X (i + 1) :=
    (𝔟.convex_measure_eq_of_det_lem_12 hg (X := Y) (by simp [Y])).trans (by simp [Y])
  have mvpoly_poly_coeff_eq_lem_106 : (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + 1) ⊓ sum_eq_of_has_deriv_lem fun i : Fin (q + 1) => X i).map (artinGaloisDef_50 K (q + 1) 0) ≤
      𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X 0 := by
    refine le_inf ((Sub.matrix_le_lem_6 _ inf_le_left).trans_eq ?_) ?_
    · rw [matrix_det_ne_zero_lem_28, ← Sub.matrix_eq_lem_46, 𝔟.convex_measure_eq_lem_1282 hg (by omega), 𝔟.convex_measure_le_lem_962 hg]
    · rintro _ ⟨x, hx, rfl⟩
      rw [convex_measure_eq_lem_4400]
      exact (matrix_linear_iff_lem_502 _ x).1 hx.2 0
  rw [matrixDef_556, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (artinGaloisDef_50 K (q + 1) 0), det_exists_lem_30, hY]
  gcongr
  exact ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone mvpoly_poly_coeff_eq_lem_106

theorem convex_measure_prop_of_sum_lem_60 (q : ℕ) (X : ℕ → M.Sub Unit) :
    𝔟.matrixDef_556 g q X ≤ ∑ i : Fin q, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [det_ne_zero_lem_138]
  | succ q ih =>
    rw [Fin.sum_univ_succ]
    exact (𝔟.convex_measure_le_lem_3956 hg q X).trans (by simpa using ih _)

theorem sum_eq_lem_618 : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) = 𝔟.artinGaloisDef_56 := by
  refine 𝔟.convex_measure_ne_zero_lem_90 fun h => hg ?_
  simp_all [matrixMatrixDef_62, Matrix.det_fin_two]

theorem convex_measure_prop_of_sum_lem_52 (q : ℕ) {X : ℕ → M.Sub Unit} (hX : ∀ i, X i = ⊥ ∨ ∀ j ≥ i, X j = ⊤) :
    𝔟.matrixDef_556 g q X = ∑ i : Fin q, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X i) := by
  induction q generalizing X with
  | zero => simp [𝔟.det_ne_zero_lem_138]
  | succ q ih =>
    rcases hX 0 with h0 | htop
    · rw [𝔟.convex_measure_eq_of_det_lem_12 hg h0, ih fun i => (hX (i + 1)).imp id fun h j hj => h (j + 1) (by omega),
        Fin.sum_univ_succ]
      simp [h0, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
    · obtain rfl : X = fun _ => ⊤ := funext fun j => htop j j.zero_le
      simpa [𝔟.det_ne_zero_lem_138, 𝔟.sum_eq_lem_618 hg] using
        𝔟.convex_measure_eq_of_det_lem_8 hg (q := 0) (X := fun _ => ⊤) (fun _ _ => rfl) (q + 1)

theorem sum_le_lem_180 (z : M.F) (q : ℕ) : 𝔟.matrixMatrixDef_154 g z q ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z * q := by
  set S := 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)
  have hc (y : M.F) (a : ℝ) : (const S).integrableMatrixMatrixDef g q y a = ∑ i : Fin q, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ y.step (a - i)) := by
    rw [integrableMatrixMatrixDef, matrixDef_556, convex_measure_eq_of_matrix_det_lem_18 S hg, convex_measure_le_lem_648, sum_eq_lem_2432]
  have h0 (a : ℝ) : 𝔟.integrableMatrixMatrixDef g q 0 a = (const S).integrableMatrixMatrixDef g q 0 a := by
    rw [hc, integrableMatrixMatrixDef, 𝔟.convex_measure_prop_of_sum_lem_52 hg]
    intro i
    simp only [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    by_cases h : a - i ≤ 0
    · exact .inr fun j hj => ite_eq_left (by linarith [(Nat.cast_le (α := ℝ)).2 hj])
    · exact .inl (ite_eq_right h)
  rw [← convex_measure_eq_of_det_lem_10 hg S, integral_eq_of_matrix_lem, integral_eq_of_matrix_lem]
  refine integral_mono (𝔟.integrable_eq_of_matrix_lem g q z 0) ((const S).integrable_eq_of_matrix_lem g q z 0) fun a => ?_
  rw [h0, hc z]
  gcongr
  exact 𝔟.convex_measure_prop_of_sum_lem_60 hg q _

theorem convex_measure_le_lem_3826 (z : M.F) : 𝔟.convex_measure_le_lem_46 g z ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g))) z :=
  le_of_tendsto (𝔟.tendsto_eq_lem_204 hg z) (eventually_atTop.2 ⟨1, fun q hq =>
    (div_le_iff₀ (by exact_mod_cast hq)).2 (𝔟.sum_le_lem_180 hg z q)⟩)

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
