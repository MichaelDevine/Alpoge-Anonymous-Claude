module
public import Proofs.PolynomialRings.MatrixLinearNs370PolynomialRingsNs662Part2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370BlocksCoreArithmeticLe
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDegNatDeg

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
  simp only [mvpoly_poly_ideal_eq_zero_lem_10, matrix_linear_prop_of_mvpoly_poly_lem_16, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem coeff_nat_deg_le_lem_90 {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) (d : ℕ) : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx => natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem coeff_nat_deg_le_of_matrix_lem_2 (H : Matrix (Fin 3) (Fin 3) K) (F : PolynomialRingsNs662 K) (d : ℕ) :
    ((mvpoly_poly_ideal_eq_zero_lem_10 H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [mvpoly_poly_ideal_eq_zero_lem_10, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine coeff_nat_deg_le_lem_90 hp (fun e => ?_) d
    rcases e with _ | _ | e <;> simp [mvpoly_poly_ideal_eq_zero_lem_10]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

abbrev MatrixLinearNs166 (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def matrixCoeffMatrixDef {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → PolynomialRingsNs662 K) : Matrix (MatrixLinearNs166 q) ι K := fun a j =>
  ((mvpoly_poly_ideal_eq_zero_lem_10 H (f j)).coeff a.1).coeff a.2
def IsMatrixMatrixEqPred2 (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (MatrixLinearNs166 q) (CombinatoricsGraphNs4 n) K := matrixCoeffMatrixDef H q fun m => prod_eq_lem_2 K m.1

theorem matrix_linear_eq_of_matrix_lem_564 {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → PolynomialRingsNs662 K}
    (hf : ∀ j, (f j).IsHomogeneous n) : IsMatrixMatrixEqPred2 H q n * matrixCoeffDef_18 f n = matrixCoeffMatrixDef H q f := by
  ext a j
  conv_rhs => rw [matrixCoeffMatrixDef, coeff_finite_of_sum_lem (hf j)]
  simp only [Matrix.mul_apply, IsMatrixMatrixEqPred2, matrixCoeffMatrixDef, matrixCoeffDef_18, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def IsMatrixLinearIffPred80 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (MatrixLinearNs166 q) :=
  MatrixLinearNs254.IsMatrixLinearIffPred68 (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : MatrixLinearNs166 q)) fun d => A (d + 1)

theorem matrix_linear_mem_lem_2352 {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (IsMatrixLinearIffPred80 q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  MatrixLinearNs254.matrix_linear_iff_lem_550 _

theorem sum_mem_lem_1424 (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    IsCoreArithmeticLePred112 (IsMatrixLinearIffPred80 q A) = ∑ d ∈ Finset.range q, IsCoreArithmeticLePred112 (A (d + 1)) := by
  rw [IsMatrixLinearIffPred80, sum_eq_of_bij_lem_2 (f := fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : MatrixLinearNs166 q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d => IsCoreArithmeticLePred112 (A (d + 1))) q

theorem matrix_linear_eq_lem_3566 {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, IsMatrixLinearIffPred80 q (A v) = IsMatrixLinearIffPred80 q fun e => ⨅ v, A v e := by
  simp only [IsMatrixLinearIffPred80, MatrixLinearNs254.IsMatrixLinearIffPred68, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]; exact iInf_comm

theorem coeff_deg_lt_of_matrix_lem {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : PolynomialRingsNs662 K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (mvpoly_poly_ideal_eq_zero_lem_10 H (matrix_linear_prop_of_mvpoly_poly_lem_16 l ^ j * F)).coeff d = matrixMatrixDef_274 g 0 ^ j * f := by
  have matrixLinearDef_1242 : mvpoly_poly_ideal_eq_zero_lem_10 H (matrix_linear_prop_of_mvpoly_poly_lem_16 l) = X * C (C c * matrixMatrixDef_274 g 0) := by
    rw [matrix_eq_lem_2720, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, matrixLinearDef_1242, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with h_lt_hyp_170
  · refine ⟨C (c ^ j) * (mvpoly_poly_ideal_eq_zero_lem_10 H F).coeff (d - j), CoreArithmeticNs112.deg_nat_deg_ne_zero_lem ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := coeff_nat_deg_le_of_matrix_lem_2 H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

theorem matrix_linear_le_of_matrix_det_lem_50 {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (matrixDef_664 g z R n).map (IsMatrixMatrixEqPred2 H q n) ≤ IsMatrixLinearIffPred80 q (CoreArithmeticNs112.complex_analytic_mem_lem g' fun j => z.step (R - j)) := by
  rw [matrixDef_664, CoreArithmeticNs170.Sub.matrix_eq_lem_46, polynomial_rings_eq_of_matrix_lem_156, matrix_linear_eq_of_matrix_lem_564 H q fun m => polynomial_rings_eq_of_matrix_lem_6 g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (matrix_linear_iff_lem_502 _ x).1 hx
  have hsum : arithmeticAction M.W (matrixCoeffMatrixDef H q fun m : CombinatoricsGraphNs4 n => prodMatrixDef g m.1) x =
      ∑ m, fun a => matrixCoeffMatrixDef H q (fun m : CombinatoricsGraphNs4 n => prodMatrixDef g m.1) a m • x m := by
    funext a; rw [matrix_sum_iff_lem_12, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => matrix_linear_mem_lem_2352.2 fun d => ?_
  obtain ⟨f, hf, hcoeff⟩ := coeff_deg_lt_of_matrix_lem hl (m.1 0) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g 1) ^ m.1 1 * matrix_linear_prop_of_mvpoly_poly_lem_16 (g 2) ^ m.1 2) d
  have core_arithmetic_eq_lem_15176 : (fun i : Fin (d + 1) => matrixCoeffMatrixDef H q (fun m : CombinatoricsGraphNs4 n => prodMatrixDef g m.1) ⟨d, i⟩ m • x m) =
      CoreArithmeticNs112.suppCoeffDef ((d : ℕ) + 1) (matrixMatrixDef_274 g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [matrixCoeffMatrixDef, CoreArithmeticNs112.suppCoeffDef, prodMatrixDef, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [core_arithmetic_eq_lem_15176]
  refine CoreArithmeticNs112.matrix_linear_mem_of_matrix_det_lem_6 hg' _ (fun r hr => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
