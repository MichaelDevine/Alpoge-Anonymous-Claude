module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphSumsNs
open ConvexMeasureNs2026 CoreArithmeticNs170.Sub
variable {k : ℕ}

def matrixDef_46 (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => matrixCoeffDef_6 (X ^ (p.2 : ℕ)) e e' r p.1

def matrixProdMatrixDef_2 (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, matrixMatrixDef_274 (submoduleZmodDef_2 v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_eq_lem_2334 {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (Matrix.of fun r p => t p.2 r p.1 : Matrix κ (ι × J) K) *
      (matrixDef_76 K fun i : ι => (i, j)).transpose = t j :=
    fun j => Matrix.ext fun r i => by simp [Matrix.mul_apply, matrixDef_76]
  refine le_antisymm (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 ?_) (iSup_le fun j => ?_)
  · rw [core_arithmetic_eq_lem_5466]
    refine core_arithmetic_le_of_matrix_sum_lem _ _ (core_arithmetic_eq_of_sum_lem_16 K ι J) fun j => CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_lem_6246 S j)
variable (D : Data2 M k) {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem matrix_linear_eq_lem_2670 (e e' : ℕ) :
    D.matrix_linear_le_lem_1634 e e' = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e' - e + 1) => D.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 K (matrixDef_46 e e')) := by
  rw [Data2.matrix_linear_le_lem_1634, ← matrix_eq_lem_2334]
  congr 1
  ext
  simp [matrixDef_46, matrixCoeffDef_6, ← pow_add, coeff_X_pow, apply_ite]
theorem matrix_linear_eq_lem_11878 (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (e e' : ℕ) :
    matrixMatrixDef_262 K (matrixCoeffDef_6 (matrixProdMatrixDef_2 submoduleZmodDef_2 D.R) e e') = matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e e' := by
  have h : (matrixProdMatrixDef_2 submoduleZmodDef_2 D.R).map (Int.castRingHom K) = D.matrix_linear_le_lem_1336 := by
    simp [matrixProdMatrixDef_2, Data2.matrix_linear_le_lem_1336, matrixMatrixDef_274, Polynomial.map_prod, hg]
  ext r i
  simp only [matrixMatrixDef_262, Matrix.map_apply, matrixCoeffDef_6, ← h, coeff_mul_X_pow', Polynomial.coeff_map]
  split_ifs <;> simp
theorem matrix_linear_eq_lem_11964 [Infinite K] (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.PolynomialRingsNs1248) :
    (D.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).step (D.PolynomialRingsNs1248 - j) =
      (((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ => D.polynomialRingsDef_1168 (j + 1)).map (matrixMatrixDef_262 K (matrixDef_46 (j + 1) (j + 1 + 2 * D.PolynomialRingsNs1248)))).tensorLiouvilleDef_10
        (matrixMatrixDef_262 K (matrixCoeffDef_6 (matrixProdMatrixDef_2 submoduleZmodDef_2 D.R) (j + 1) (j + 1 + 2 * D.PolynomialRingsNs1248)))).map
          (matrixMatrixDef_262 K (matrixDef_770 p (j + 1))) := by
  have he : matrixDef_770 ((p.1 : K), (p.2 : K)) (j + 1) = matrixMatrixDef_262 K (matrixDef_770 p (j + 1)) := by
    ext; simp [matrixDef_770]
  have hi : D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 - j) = j + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, Int.ceil_sub_natCast, Int.ceil_natCast]; omega
  rw [D.convex_measure_eq_lem_4358, hi, D.matrix_linear_eq_lem_7538 _ hp, Data2.matrix_linear_le_lem_2438,
    min_eq_left (by omega), matrix_linear_eq_lem_2670, matrix_linear_eq_lem_11878 D hg, he]
end Field

theorem matrix_coeff_lt_lem_2 (e e' : ℕ) : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_46 e e')) 1 := by
  intro r c
  simp only [matrixMatrixDef_262, Matrix.map_apply, matrixDef_46, matrixCoeffDef_6, ← pow_add, coeff_X_pow]
  split_ifs <;> simp
theorem matrix_linear_prop_lem_2266 (p : ℤ × ℤ) (j : ℕ) :
    IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_770 p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  have hi := i.2
  have h : p.1.natAbs ^ (i : ℕ) * p.2.natAbs ^ (j + 1 - 1 - i) ≤ max p.1.natAbs p.2.natAbs ^ j :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]; congr 1; omega)
  simp only [matrixMatrixDef_262, Matrix.map_apply, matrixDef_770]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast h
variable {A : MatrixLinearNs110} (E : MatrixLinearNs110.WittSubspaceNs624 A k)

theorem coeff_abs_sum_le_lem_2 (i : ℕ) :
    |(matrixProdMatrixDef_2 E.submoduleZmodDef_2 E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.PolynomialRingsNs1248) := by
  have hH : ∀ v a b, |E.submoduleZmodDef_2 v a b| ≤ E.H := fun v a b => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have key : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, matrixMatrixDef_274 (E.submoduleZmodDef_2 v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; simp [coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact CoreArithmeticFieldNs48.coeff_abs_le_lem_66 ih (hH a 0 0) (hH a 0 1) _ i
  exact key _ i
theorem matrix_linear_prop_lem_542 (e e' : ℕ) :
    IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (matrixProdMatrixDef_2 E.submoduleZmodDef_2 E.R) e e')) ((2 * E.H) ^ (2 * E.PolynomialRingsNs1248)) := by
  intro r c
  simp only [matrixMatrixDef_262, Matrix.map_apply, matrixCoeffDef_6, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast coeff_abs_sum_le_lem_2 E _
  · simp
end CombinatoricsGraphSumsNs
end PlacedTensorLiouville
