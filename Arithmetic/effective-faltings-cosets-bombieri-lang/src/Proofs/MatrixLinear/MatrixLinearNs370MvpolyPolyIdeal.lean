module

public import Proofs.PolynomialRings.MatrixLinearNs370PolynomialRingsNs662
public import Proofs.CoreArithmetic.MatrixLinearNs370BlocksCoreArithmeticLe
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDegNatDeg

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs356
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {n : ℕ}

def mvpoly_poly_ideal_eq_zero_lem_10 (H : Matrix (Fin 3) (Fin 3) K) : PolynomialRingsNs662 K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem matrix_eq_lem_2720 (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : mvpoly_poly_ideal_eq_zero_lem_10 H (matrix_linear_prop_of_mvpoly_poly_lem_16 l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [mvpoly_poly_ideal_eq_zero_lem_10, matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem coeff_nat_deg_le_of_matrix_lem_2 (H : Matrix (Fin 3) (Fin 3) K) (F : PolynomialRingsNs662 K) (d : ℕ) :
    ((mvpoly_poly_ideal_eq_zero_lem_10 H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [mvpoly_poly_ideal_eq_zero_lem_10, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, mvpoly_poly_ideal_eq_zero_lem_10, MvPolynomial.aeval_X, ← mvpoly_poly_ideal_eq_zero_lem_10, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev MatrixLinearNs166 (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def matrixCoeffMatrixDef {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → PolynomialRingsNs662 K) : Matrix (MatrixLinearNs166 q) ι K := fun a j =>
  ((mvpoly_poly_ideal_eq_zero_lem_10 H (f j)).coeff a.1).coeff a.2
def IsMatrixMatrixEqPred2 (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (MatrixLinearNs166 q) (CombinatoricsGraphNs4 n) K := matrixCoeffMatrixDef H q fun m => prod_eq_lem_2 K m.1

theorem matrix_linear_eq_of_matrix_lem_564 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → PolynomialRingsNs662 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : IsMatrixMatrixEqPred2 H q n * matrixCoeffDef_18 f n = matrixCoeffMatrixDef H q f := by
  ext a j
  exact coeff_eq_of_sum_lem_2 (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (mvpoly_poly_ideal_eq_zero_lem_10 H).toLinearMap) (hf j)

def IsMatrixLinearIffPred80 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (MatrixLinearNs166 q) :=
  MatrixLinearNs254.IsMatrixLinearIffPred68 (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : MatrixLinearNs166 q)) fun d => A (d + 1)

theorem matrix_linear_mem_lem_2352 {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (IsMatrixLinearIffPred80 q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := MatrixLinearNs254.matrix_linear_iff_lem_550 _

theorem sum_mem_lem_1424 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    IsCoreArithmeticLePred112 (IsMatrixLinearIffPred80 q A) = ∑ d ∈ Finset.range q, IsCoreArithmeticLePred112 (A (d + 1)) := by
  rw [IsMatrixLinearIffPred80, sum_eq_of_bij_lem_2 Function.bijective_id, Finset.sum_range fun d => IsCoreArithmeticLePred112 (A (d + 1))]

theorem matrix_linear_eq_lem_3566 {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, IsMatrixLinearIffPred80 q (A v) = IsMatrixLinearIffPred80 q fun e => ⨅ v, A v e :=
  submodule_iff_lem_212 fun _ => by simp only [MatrixLinearNs254.matrix_linear_iff_lem_2, matrix_linear_mem_lem_2352]; exact forall_comm

theorem coeff_deg_lt_of_matrix_lem {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : PolynomialRingsNs662 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (mvpoly_poly_ideal_eq_zero_lem_10 H (matrix_linear_prop_of_mvpoly_poly_lem_16 l ^ j * F)).coeff d = matrixMatrixDef_274 g 0 ^ j * f := by
  have e : mvpoly_poly_ideal_eq_zero_lem_10 H (matrix_linear_prop_of_mvpoly_poly_lem_16 l) = C (matrixMatrixDef_274 g 0) * C (C c) * X := by
    simp only [matrix_eq_lem_2720, hl, matrixMatrixDef_274, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (coeff_nat_deg_le_of_matrix_lem_2 H F (d - j))
    exact CoreArithmeticNs112.deg_nat_deg_ne_zero_lem (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem matrix_linear_le_of_matrix_det_lem_50 {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (matrixDef_664 g z R n).map (IsMatrixMatrixEqPred2 H q n) ≤ IsMatrixLinearIffPred80 q (CoreArithmeticNs112.complex_analytic_mem_lem g' fun j => z.step (R - j)) := by
  rw [matrixDef_664, CoreArithmeticNs170.Sub.matrix_eq_lem_46, polynomial_rings_eq_of_matrix_lem_156, matrix_linear_eq_of_matrix_lem_564 H q (polynomial_rings_eq_of_matrix_lem_6 g)]
  rintro _ ⟨x, hx, rfl⟩
  refine matrix_linear_mem_lem_2352.2 fun d => ?_
  have e : (fun i => arithmeticAction M.W (matrixCoeffMatrixDef H q fun m : CombinatoricsGraphNs4 n => prodMatrixDef g m.1) x ⟨d, i⟩) =
      ∑ m : CombinatoricsGraphNs4 n, CoreArithmeticNs112.suppCoeffDef (d + 1) ((mvpoly_poly_ideal_eq_zero_lem_10 H (prodMatrixDef g m.1)).coeff d) (x m) := by
    funext i
    rw [matrix_sum_iff_lem_12, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := coeff_deg_lt_of_matrix_lem hl (m.1 0) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ^ m.1 1 * matrix_linear_prop_of_mvpoly_poly_lem_16 (g 2) ^ m.1 2) d
  rw [prodMatrixDef, Fin.prod_univ_three, mul_assoc, e]
  refine CoreArithmeticNs112.matrix_linear_mem_of_matrix_det_lem_6 hg' _ (fun r hr => z.anti ?_ ((matrix_linear_iff_lem_502 _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
