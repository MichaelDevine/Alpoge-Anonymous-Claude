module

public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGalois416
public import Proofs.MatrixLinear.PlacedTensorLiouvilleComplexAnalyticMemPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

noncomputable section
open Polynomial
namespace AnalyticZeroFree
open PlacedTensorLiouville ConvexMeasureNs2026 MatrixLinearNs1020

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_linear_iff_lem_478 {J : Type} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (sum_eq_of_has_deriv_lem A).1 ↔ ∀ j, (fun _ : Unit => y j) ∈ (A j).1 := by
  classical
  unfold sum_eq_of_has_deriv_lem
  rw [MatrixLinearNs254.matrix_linear_iff_lem_2]
  refine forall_congr' fun j => ?_
  have h : arithmeticAction M.W (fun (_ : Unit) (i : J) => if i = j then (1 : K) else 0) y = fun _ : Unit => y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show arithmeticAction M.W _ y ∈ (A j).1 ↔ _
  rw [h]

theorem matrix_linear_eq_lem_3350 (U : ℕ → M.Sub Unit) (e : ℕ) :
    (complex_analytic_mem_lem U (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 (1 : K) 0 e) = complex_analytic_mem_lem (fun j => U (j + 1)) e := by
  have hX : matrixDef_328 (1 : K) 0 e = matrixCoeffDef_6 (X ^ 1 : K[X]) e (e + 1) := by
    rw [matrix_coeff_eq_lem_4]; simp
  ext x
  show arithmeticAction M.W (matrixDef_328 (1 : K) 0 e) x ∈ (complex_analytic_mem_lem U (e + 1)).1 ↔ x ∈ (complex_analytic_mem_lem (fun j => U (j + 1)) e).1
  rw [hX, matrix_linear_eq_lem_1976]
  simp only [complex_analytic_mem_lem]
  rw [matrix_linear_iff_lem_478, matrix_linear_iff_lem_478, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

theorem matrix_linear_eq_of_matrix_det_lem_6 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) (e : ℕ) :
    (coreArithmeticDef_22 g U (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 (g 0 0) (g 0 1) e) = coreArithmeticDef_22 g (fun j => U (j + 1)) e := by
  have hF : ∀ n, IsUnit (matrixDef_736 g n).det := fun n => (det_ne_zero_of_matrix_lem_50 hg n).isUnit
  have key : matrixDef_328 (g 0 0) (g 0 1) e * matrixDef_736 g e = matrixDef_736 g (e + 1) * matrixDef_328 (1 : K) 0 e := by
    rw [det_eq_lem_196 hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have artin_galois_eq_lem_4406 : (matrixDef_736 g (e + 1))⁻¹ * matrixDef_328 (g 0 0) (g 0 1) e = matrixDef_328 (1 : K) 0 e * (matrixDef_736 g e)⁻¹ := by
    calc (matrixDef_736 g (e + 1))⁻¹ * matrixDef_328 (g 0 0) (g 0 1) e
        = (matrixDef_736 g (e + 1))⁻¹ * (matrixDef_328 (g 0 0) (g 0 1) e * matrixDef_736 g e) * (matrixDef_736 g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = matrixDef_328 (1 : K) 0 e * (matrixDef_736 g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [coreArithmeticDef_22]
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, artin_galois_eq_lem_4406, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_linear_eq_lem_3350]

theorem matrix_linear_eq_of_matrix_det_lem_112 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (coreArithmeticDef_22 g U e'').tensorLiouvilleDef_10 (matrixCoeffDef_6 (matrixMatrixDef_274 g 0 ^ m) e e'') = coreArithmeticDef_22 g (fun j => U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (matrixMatrixDef_274 g 0 ^ m).natDegree + e ≤ e + m := by
      have := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 0 m; omega
    rw [pow_succ', ← MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 (matrixMatrixDef_274 g 0) hp (e + (m + 1)), ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
    have hl : matrixCoeffDef_6 (matrixMatrixDef_274 g 0) (e + m) (e + (m + 1)) = matrixDef_328 (g 0 0) (g 0 1) (e + m) :=
      (matrix_coeff_eq_lem_4 _ _ _).symm
    rw [hl]
    erw [matrix_linear_eq_of_matrix_det_lem_6 hg U (e + m)]
    rw [ih (fun j => U (j + 1)) e (e + m) rfl]
    congr 1

theorem matrix_linear_eq_of_matrix_det_lem_114 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (coreArithmeticDef_22 g U e'').tensorLiouvilleDef_10 (matrixCoeffDef_6 (matrixMatrixDef_274 g' 0 ^ m) e e'') = coreArithmeticDef_22 g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (matrixMatrixDef_274 g' 0 ^ m).natDegree + e ≤ e + m := by
      have := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g' 0 m; omega
    rw [pow_succ', ← MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 (matrixMatrixDef_274 g' 0) hp (e + (m + 1)), ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
    have hl : matrixCoeffDef_6 (matrixMatrixDef_274 g' 0) (e + m) (e + (m + 1)) = matrixDef_328 (g' 0 0) (g' 0 1) (e + m) :=
      (matrix_coeff_eq_lem_4 _ _ _).symm
    rw [hl]
    erw [matrix_linear_eq_of_det_mono_lem hg hU h (e + m)]
    exact ih e (e + m) rfl

theorem sum_prod_mem_of_matrix_det_lem {k : ℕ} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (subsetLogPrice : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) (S : Finset (Fin k))
    (hS : ∀ w ∈ S, g 0 0 * subsetLogPrice w 0 1 - g 0 1 * subsetLogPrice w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (coreArithmeticDef_22 g U e'').tensorLiouvilleDef_10 (matrixCoeffDef_6 (∏ w ∈ S, matrixMatrixDef_274 (subsetLogPrice w) 0 ^ s w) e e'') = coreArithmeticDef_22 g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, matrixMatrixDef_274 (subsetLogPrice w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := Polynomial.natDegree_prod_le S (fun w => matrixMatrixDef_274 (subsetLogPrice w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (matrixMatrixDef_274 (subsetLogPrice w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ 0 _
      omega
    rw [← MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ hp e'', ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      matrix_linear_eq_of_matrix_det_lem_114 hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end AnalyticZeroFree
