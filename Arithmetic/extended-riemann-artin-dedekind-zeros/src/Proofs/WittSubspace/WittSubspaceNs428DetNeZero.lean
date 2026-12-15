module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852
public import Proofs.WittSubspace.CoreArithmeticNs1810WittSubspaceLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs428

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)


theorem det_ne_zero_lem_174 (v : Fin k) : (F.E.g v).det ≠ 0 := by
  have h1 := (Int.castRingHom ℚ).map_det (F.E.submoduleZmodDef_2 v)
  rw [RingHom.mapMatrix_apply, F.E.one v] at h1
  rw [F.E.cast v]
  have : (matrixMatrixDef_262 ℚ (F.E.submoduleZmodDef_2 v)).det = 1 := by simpa [matrixMatrixDef_262] using h1.symm
  rw [this]; exact one_ne_zero

theorem poly_eq_lem_158 (b : ℕ) :
    matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (Polynomial.X : ℤ[X]) b b) = matrixCoeffDef_6 (Polynomial.X : ℚ[X]) b b := by
  ext r j
  simp only [matrixMatrixDef_262, Matrix.map_apply, matrixCoeffDef_6, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem matrix_linear_ne_zero_lem_192 (v : Fin k) : F.matrix_linear_eq_lem_10600 v ≠ 0 := by
  unfold WittSubspaceNs1028.matrix_linear_eq_lem_10600 WittSubspaceNs1028.polyProdDef_6
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem padic_val_eq_of_prime_lem_4 (ℓ : Nat.Primes) (d : ℤ) (i : ℕ) :
    padicValInt ℓ (d ^ i) = i * padicValInt ℓ d := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  unfold padicValInt
  rw [Int.natAbs_pow]
  exact padicValNat.pow _ i

theorem poly_coeff_eq_lem_54 (v : Fin k) (i : ℕ) :
    (((F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 = F.matrix_linear_eq_lem_10600 v ^ i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_comp]
  simp [WittSubspaceNs1028.matrix_linear_eq_lem_10600]

theorem poly_padic_val_eq_of_prime_lem (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b i : ℕ) :
    (A.pl ℓ).T.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b))
        (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b)).map
          (matrixCoeffDef_6 (((F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal (𝔟.artinGaloisDef_56 * (i * b) * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ)) := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [CoreArithmeticNs3730.sum_eq_lem_2270]
  have key : ∀ v, (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b))
      ((A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b)).map
        (matrixCoeffDef_6 (((F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal ((i * (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ)) * ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b)) := by
    intro v
    have matrix_eq_zero_lem_168 : ((𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b).map (matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (Polynomial.X : ℤ[X]) b b)) :
        A.M.Sub (Fin b)) ≤ 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b := by
      rw [poly_eq_lem_158]; exact MatrixLinearNs1896.matrix_le_lem_232 𝔟 (det_ne_zero_lem_174 F v) _ b
    have hf : (((F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 ≠ 0 := by
      rw [poly_coeff_eq_lem_54 F]; exact pow_ne_zero _ (matrix_linear_ne_zero_lem_192 F v)
    rw [padic_val_coeff_eq_of_poly_prime_lem_2 ℓ matrix_eq_zero_lem_168 hf, poly_coeff_eq_lem_54 F, padic_val_eq_of_prime_lem_4 ℓ]
    push_cast; ring_nf
  simp_rw [key]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (ConvexMeasureNs826.matrix_le_lem_220 _)]
  congr 1
  simp_rw [MatrixLinearNs1896.convex_measure_eq_lem_3672 𝔟 (det_ne_zero_lem_174 F _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs428
