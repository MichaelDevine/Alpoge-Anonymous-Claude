module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5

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
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp [trunc]
    · rw [trunc, ite_eq_right fun e => hj (Fin.ext e.symm), zero_smul]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right fun e' : (i : ℕ) = j => h (e' ▸ j.2), zero_smul]

theorem matrix_linear_eq_lem_1976 (q : ℕ) (x : Fin q → M.W) :
    arithmeticAction M.W (matrixCoeffDef_6 (X ^ 1 : K[X]) q (q + 1)) x = Fin.cons 0 x := by
  funext r
  rw [matrix_sum_iff_lem_12]
  simp only [matrixCoeffDef_6, ← pow_add, coeff_X_pow]
  refine Fin.cases ?_ (fun r => ?_) r
  · exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by simp; omega), zero_smul]
  · rw [Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)]
    · simp [add_comm]
    · rw [ite_eq_right fun e => hj (Fin.ext (by simp at e; omega)), zero_smul]

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixDef_556 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (X : ℕ → M.Sub Unit) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q ⊓ sum_eq_of_has_deriv_lem fun i : Fin q => X i)

theorem det_ne_zero_lem_138 (X : ℕ → M.Sub Unit) : 𝔟.matrixDef_556 g 0 X = 0 := by
  rw [matrixDef_556, matrix_linear_eq_lem_11300 (_ ⊓ _) ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

theorem convex_measure_eq_of_det_lem (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X q = ⊤) :
    𝔟.matrixDef_556 g (q + 1) X = 𝔟.matrixDef_556 g q X + 𝔟.artinGaloisDef_56 := by
  have pre : (sum_eq_of_has_deriv_lem fun i : Fin (q + 1) => X i) = (sum_eq_of_has_deriv_lem fun i : Fin q => X i).tensorLiouvilleDef_10 (trunc K q (q + 1)) := by
    refine submodule_iff_lem_212 fun x => ?_
    simp only [Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_502, matrix_linear_eq_lem_8420, Fin.forall_fin_succ', Fin.val_last, h, Sub.submodule_iff_lem_4, and_true]
    refine forall_congr' fun i => ?_
    rw [dite_eq_left (i.2.trans q.lt_succ_self)]
    rfl
  have matrix_linear_mem_lem_64 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc K q (q + 1)) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (q + 1))
  rw [𝔟.convex_measure_eq_lem_1282 hg q.le_succ, 𝔟.convex_measure_eq_lem_3672 hg, 𝔟.convex_measure_eq_lem_3672 hg] at matrix_linear_mem_lem_64
  rw [matrixDef_556, matrixDef_556, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc K q (q + 1)), pre, submodule_matrix_eq_lem_14, 𝔟.convex_measure_eq_lem_1282 hg q.le_succ, inf_assoc,
    inf_eq_right.2 (Sub.matrix_le_lem_8 _ bot_le)]
  push_cast at matrix_linear_mem_lem_64
  linarith

theorem convex_measure_eq_of_det_lem_12 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : X 0 = ⊥) :
    𝔟.matrixDef_556 g (q + 1) X = 𝔟.matrixDef_556 g q fun i => X (i + 1) := by
  rw [matrixDef_556, matrixDef_556, ← ConvexMeasureNs826.core_arithmetic_prop_of_matrix_lem_88 (matrix_linear_prop_of_nat_deg_lem_2 (pow_ne_zero 1 X_ne_zero) q 1 (by simp)),
    ← 𝔟.convex_measure_le_lem_2844 hg q 1, inf_comm (Sub.tensorLiouvilleDef_10 _ _), submodule_matrix_eq_lem_14, inf_comm]
  congr 2
  refine submodule_iff_lem_212 fun x => ?_
  simp only [Sub.polynomial_rings_iff_lem_6, matrix_linear_iff_lem_502, matrix_linear_eq_lem_1976, Fin.forall_fin_succ, Fin.val_zero, h, Sub.submodule_iff_lem_2, Fin.val_succ]
  constructor
  · rintro ⟨h₀, hx⟩
    exact ⟨Fin.tail x, hx, by rw [← show x 0 = 0 from congrFun h₀ (), Fin.cons_self_tail]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

theorem convex_measure_eq_of_det_lem_8 (hg : g.det ≠ 0) {q : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i ≥ q, X i = ⊤) (n : ℕ) :
    𝔟.matrixDef_556 g (q + n) X = 𝔟.matrixDef_556 g q X + n * 𝔟.artinGaloisDef_56 := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, 𝔟.convex_measure_eq_of_det_lem hg (h _ (by omega)), ih]; push_cast; ring

theorem convex_measure_eq_of_det_lem_6 (hg : g.det ≠ 0) (q : ℕ) {n : ℕ} {X : ℕ → M.Sub Unit} (h : ∀ i < n, X i = ⊥) :
    𝔟.matrixDef_556 g (q + n) X = 𝔟.matrixDef_556 g q fun i => X (i + n) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, 𝔟.convex_measure_eq_of_det_lem_12 hg (h 0 (by omega)), ih fun i hi => h _ (by omega)]
    rfl

theorem convex_measure_eq_of_det_lem_2 (hg : g.det ≠ 0) (X : ℕ → M.Sub Unit) :
    𝔟.matrixDef_556 g 1 X = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) ⊓ X 0) := by
  have co : ∀ x : Fin 1 → M.W, arithmeticAction M.W (artinGaloisDef_50 K 1 0) x = fun _ => x 0 := fun x => by
    funext u
    simp [matrix_sum_iff_lem_12, artinGaloisDef_50]
  have ker : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (artinGaloisDef_50 K 1 0) ⊥ = ⊥ := bot_unique fun x hx => by
    rw [Sub.matrix_linear_iff_of_matrix_lem, co] at hx
    exact Sub.submodule_iff_lem_2.2 (funext fun i => by rw [Subsingleton.elim i 0]; exact congrFun (Sub.submodule_iff_lem_2.1 hx) ())
  rw [matrixDef_556, ← ConvexMeasureNs826.core_arithmetic_prop_of_matrix_lem_88 ker, ← 𝔟.convex_measure_le_lem_962 hg, ← submodule_matrix_eq_lem_14]
  congr 3
  exact submodule_iff_lem_212 fun x => by simp [matrix_linear_iff_lem_502, co]

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
