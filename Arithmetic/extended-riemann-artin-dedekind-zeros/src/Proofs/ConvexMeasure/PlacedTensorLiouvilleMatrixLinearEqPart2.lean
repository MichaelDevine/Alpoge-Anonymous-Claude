module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem matrix_linear_eq_lem_8420 (q e : ℕ) (x : Fin e → M.W) (i : Fin q) :
    arithmeticAction M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [matrix_sum_iff_lem_12]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i, h⟩ fun j hj => ?_] <;> simp [trunc]
    exact fun e => absurd (Fin.ext e.symm) hj
  · exact Finset.sum_eq_zero fun j _ => by simp [trunc, show (i : ℕ) ≠ j by omega]

theorem matrix_linear_eq_lem_1976 (q : ℕ) (x : Fin q → M.W) :
    arithmeticAction M.W (matrixCoeffDef_6 (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;>
    simp [matrix_sum_iff_lem_12, matrixCoeffDef_6, Polynomial.coeff_X_pow, Fin.val_eq_val]

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixDef_556 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q ⊓ sum_eq_of_has_deriv_lem fun i : Fin q => X i)

theorem det_ne_zero_lem_138 (X : ℕ → M.Sub Unit) : 𝔟.matrixDef_556 g 0 X = 0 := by
  rw [matrixDef_556, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (_ ⊓ _) ⊤, ConvexMeasureNs826.card_eq_lem_38]
  simp

theorem convex_measure_eq_of_det_lem (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.matrixDef_556 g (q + 1) X = 𝔟.matrixDef_556 g q X + 𝔟.artinGaloisDef_56 := by
  have hD : (sum_eq_of_has_deriv_lem fun i : Fin (q + 1) => X i) =
      (sum_eq_of_has_deriv_lem fun i : Fin q => X i).tensorLiouvilleDef_10 (trunc K q (q + 1)) := by
    refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => ?_
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_502, matrix_linear_iff_lem_502, Fin.forall_fin_succ']
    simp [matrix_linear_eq_lem_8420, h]
    rfl
  have matrix_eq_zero_lem_168 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc K q (q + 1)) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + 1))
  rw [𝔟.convex_measure_eq_lem_1282 hg q.le_succ, 𝔟.convex_measure_eq_lem_3672 hg, 𝔟.convex_measure_eq_lem_3672 hg] at matrix_eq_zero_lem_168
  unfold matrixDef_556
  rw [hD, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc K q (q + 1)) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + 1) ⊓ _), CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14,
    𝔟.convex_measure_eq_lem_1282 hg q.le_succ, inf_assoc, ← CoreArithmeticNs170.Sub.matrix_eq_lem_32, inf_bot_eq]
  push_cast at matrix_eq_zero_lem_168
  linarith

theorem convex_measure_eq_of_det_lem_12 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.matrixDef_556 g (q + 1) X = 𝔟.matrixDef_556 g q fun i => X (i + 1) := by
  have hinj : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixCoeffDef_6 (Polynomial.X ^ 1 : K[X]) q (q + 1)) (⊥ : M.Sub (Fin (q + 1))) =
      ⊥ :=
    eq_bot_iff.2 fun x hx => CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 <| funext fun i => by
      simpa only [matrix_linear_eq_lem_1976, Fin.cons_succ, Pi.zero_apply] using congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 hx) i.succ
  have hD : (sum_eq_of_has_deriv_lem fun i : Fin q => X (i + 1)) =
      (sum_eq_of_has_deriv_lem fun i : Fin (q + 1) => X i).tensorLiouvilleDef_10 (matrixCoeffDef_6 (Polynomial.X ^ 1 : K[X]) q (q + 1)) := by
    refine CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => ?_
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_502, matrix_linear_iff_lem_502, matrix_linear_eq_lem_1976, Fin.forall_fin_succ]
    simp
    exact fun _ => (X 0).1.zero_mem
  have hle : (sum_eq_of_has_deriv_lem fun i : Fin (q + 1) => X i) ≤
      CoreArithmeticNs170.Sub.map (matrixCoeffDef_6 (Polynomial.X ^ 1 : K[X]) q (q + 1)) ⊤ := fun y hy => by
    have h0 : (fun _ : Unit => y 0) = 0 := by simpa [h, CoreArithmeticNs170.Sub.submodule_iff_lem_2] using (matrix_linear_iff_lem_502 _ _).1 hy 0
    replace h0 : y 0 = 0 := congrFun h0 ()
    exact ⟨Fin.tail y, CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, by rw [matrix_linear_eq_lem_1976, ← h0, Fin.cons_self_tail]⟩
  unfold matrixDef_556
  rw [hD, ← 𝔟.convex_measure_le_lem_2844 hg q 1, ← CoreArithmeticNs170.Sub.matrix_eq_lem_32, ← ConvexMeasureNs826.core_arithmetic_prop_of_matrix_lem_88 hinj,
    CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, inf_eq_right.2 (inf_le_right.trans hle)]

theorem convex_measure_eq_of_det_lem_8 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.matrixDef_556 g (q + n) X = 𝔟.matrixDef_556 g q X + n * 𝔟.artinGaloisDef_56 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.convex_measure_eq_of_det_lem hg (h _ (by omega)), ih]
    push_cast
    ring

theorem convex_measure_eq_of_det_lem_6 (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.matrixDef_556 g (q + n) X = 𝔟.matrixDef_556 g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, 𝔟.convex_measure_eq_of_det_lem_12 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    simp only [add_assoc]

theorem convex_measure_eq_of_det_lem_2 (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.matrixDef_556 g 1 X = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X 0) := by
  have hact (x : Fin 1 → M.W) : arithmeticAction M.W (artinGaloisDef_50 K 1 0) x = fun _ => x 0 := by
    funext u
    simp [matrix_sum_iff_lem_12, artinGaloisDef_50]
  have hinj : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (artinGaloisDef_50 K 1 0) (⊥ : M.Sub Unit) = ⊥ := eq_bot_iff.2 fun x hx =>
    CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (funext fun i => by
      simpa [hact, Subsingleton.elim i 0] using congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 hx) ())
  have hD : (sum_eq_of_has_deriv_lem fun i : Fin 1 => X i) = (X 0).tensorLiouvilleDef_10 (artinGaloisDef_50 K 1 0) :=
    CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun x => by simp [matrix_linear_iff_lem_502, hact, Fin.forall_fin_one]
  unfold matrixDef_556
  rw [← ConvexMeasureNs826.core_arithmetic_prop_of_matrix_lem_88 hinj, hD, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, 𝔟.convex_measure_le_lem_962 hg]

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
