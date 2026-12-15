module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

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

def matrixProdMatrixDef_2 (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] := ∏ v, matrixMatrixDef_274 (submoduleZmodDef_2 v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem matrix_eq_lem_2334 {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : arithmeticAction M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, arithmeticAction M.W (t j) fun i => x (i, j) := by
      funext r
      simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, matrix_linear_iff_lem_6.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (matrixDef_76 K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, matrixDef_76]
    rw [block, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_lem_6246 S j)

variable (D : Data2 M k) {submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem matrix_linear_eq_lem_2670 (e e' : ℕ) :
    D.matrix_linear_le_lem_1634 e e' = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e' - e + 1) => D.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 K (matrixDef_46 e e')) := by
  rw [Data2.matrix_linear_le_lem_1634, ← matrix_eq_lem_2334]
  congr 1
  ext r p
  simpa [matrixDef_46] using (congrFun₂ (poly_matrix_coeff_eq_lem (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem matrix_linear_eq_lem_11878 (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) (e e' : ℕ) :
    matrixMatrixDef_262 K (matrixCoeffDef_6 (matrixProdMatrixDef_2 submoduleZmodDef_2 D.R) e e') = matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e e' := by
  refine (poly_matrix_coeff_eq_lem (Int.castRingHom K) _ e e').trans (congrArg (matrixCoeffDef_6 · e e') ?_)
  simp [matrixProdMatrixDef_2, Data2.matrix_linear_le_lem_1336, matrixMatrixDef_274, hg, Polynomial.map_prod]

theorem matrix_linear_eq_lem_11964 [Infinite K] (hg : ∀ v, D.g v = matrixMatrixDef_262 K (submoduleZmodDef_2 v)) {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.PolynomialRingsNs1248) :
    (D.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).step (D.PolynomialRingsNs1248 - j) =
      (((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ => D.polynomialRingsDef_1168 (j + 1)).map (matrixMatrixDef_262 K (matrixDef_46 (j + 1) (j + 1 + 2 * D.PolynomialRingsNs1248)))).tensorLiouvilleDef_10
        (matrixMatrixDef_262 K (matrixCoeffDef_6 (matrixProdMatrixDef_2 submoduleZmodDef_2 D.R) (j + 1) (j + 1 + 2 * D.PolynomialRingsNs1248)))).map (matrixMatrixDef_262 K (matrixDef_770 p (j + 1))) := by
  have idx : D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 - j) = j + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, show (D.PolynomialRingsNs1248 - j : ℝ) = ((D.PolynomialRingsNs1248 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.convex_measure_eq_lem_4358, idx, D.matrix_linear_eq_lem_7538 _ hp, Data2.matrix_linear_le_lem_2438, min_eq_left (by omega), ← matrix_linear_eq_lem_2670, matrix_linear_eq_lem_11878 D hg]
  exact congrArg (CoreArithmeticNs170.Sub.map · _) (matrix_linear_eq_lem_11462 (Int.castRingHom K) p _).symm
end Field

theorem matrix_coeff_lt_lem_2 (e e' : ℕ) : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_46 e e')) 1 := by
  intro r p
  simp only [matrixDef_46, matrixCoeffDef_6, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem matrix_linear_prop_lem_2266 (p : ℤ × ℤ) (j : ℕ) :
    IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixDef_770 p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (matrixDef_770 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [matrixDef_770, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : MatrixLinearNs110} (E : MatrixLinearNs110.WittSubspaceNs624 A k)

theorem coeff_abs_sum_le_lem_2 (i : ℕ) : |(matrixProdMatrixDef_2 E.submoduleZmodDef_2 E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.PolynomialRingsNs1248) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, matrixMatrixDef_274 (E.submoduleZmodDef_2 v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      intro i
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176, mul_comm, mul_add, add_comm, pow_add]
      exact CoreArithmeticFieldNs48.coeff_abs_le_lem_66 ih (CoreArithmeticFieldNs48.abs_le_lem_1558 E v 0 0) (CoreArithmeticFieldNs48.abs_le_lem_1558 E v 0 1) _ i
  exact part Finset.univ i

theorem matrix_linear_prop_lem_542 (e e' : ℕ) :
    IsAbsMatrixLePred (matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (matrixProdMatrixDef_2 E.submoduleZmodDef_2 E.R) e e')) ((2 * E.H) ^ (2 * E.PolynomialRingsNs1248)) := by
  intro r i
  have int : |matrixCoeffDef_6 (matrixProdMatrixDef_2 E.submoduleZmodDef_2 E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.PolynomialRingsNs1248) := by
    rw [matrixCoeffDef_6, coeff_mul_X_pow']
    split_ifs
    · exact coeff_abs_sum_le_lem_2 E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end CombinatoricsGraphSumsNs
end PlacedTensorLiouville
