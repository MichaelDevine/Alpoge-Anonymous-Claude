module
public import Proofs.CombinatoricsGraph.WittSubspaceNs470PolyCoeffEq
public import Proofs.WittSubspace.WittSubspaceNs470PadicSumMem
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs650PolyNatDeg
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart59
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

namespace CoreArithmeticNs1226

theorem coeff_eq_of_nat_deg_sum_lem {K : Type} [CommRing K] (Q G : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * Polynomial.X ^ (j : ℕ)).coeff r * G.coeff j = (Q * G).coeff r := by
  rw [mul_comm Q G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => G.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * Polynomial.X ^ j).coeff r * G.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem artin_galois_eq_lem_8186 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    matrixCoeffDef_6 Q n n * matrixCoeffDef_6 R n n = matrixCoeffDef_6 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, matrixCoeffDef_6]
  rw [coeff_eq_of_nat_deg_sum_lem Q (R * Polynomial.X ^ (i : ℕ)) r.2, mul_assoc]

theorem core_arithmetic_eq_lem_1040 (q : ℤ[X]) (e e' : ℕ) :
    matrixMatrixDef_262 ℚ (matrixCoeffDef_6 q e e') = matrixCoeffDef_6 (q.map (Int.castRingHom ℚ)) e e' := by
  rw [← ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
  rfl

theorem witt_subspace_le_lem_382 {R : Type} [CommRing R] {N : CoreArithmeticNs170 R} {ι J : Type} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] (v : J) (T : J → N.Sub ι) :
    (T v).map (IsCoreArithmeticExistsPred526 R (fun i : ι => (i, v)))ᵀ ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 T := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [matrix_sum_iff_lem_12, Finset.sum_eq_single i]
    · simp [IsCoreArithmeticExistsPred526, Matrix.transpose_apply]
    · intro c _ hc
      simp [IsCoreArithmeticExistsPred526, Matrix.transpose_apply, Ne.symm hc]
    · simp
  · have h0 : (fun i => arithmeticAction N.W (IsCoreArithmeticExistsPred526 R (fun i : ι => (i, v)))ᵀ x (i, j)) = 0 := by
      funext i
      rw [matrix_sum_iff_lem_12]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [IsCoreArithmeticExistsPred526, Matrix.transpose_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem core_arithmetic_eq_lem_19710 {b k : ℕ} (m : Fin k) :
    matrixDef_168 (Fin b) m * (IsCoreArithmeticExistsPred526 ℤ (fun i : Fin b => (i, m)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, m)]
  · by_cases h : i = i' <;> simp [matrixDef_168, IsCoreArithmeticExistsPred526, Matrix.transpose_apply, h]
  · intro c _ hc
    simp [matrixDef_168, IsCoreArithmeticExistsPred526, Matrix.transpose_apply, hc]
  · simp

theorem core_arithmetic_eq_zero_lem_782 {b k : ℕ} (m : Fin k) :
    low (Fin b) m * (IsCoreArithmeticExistsPred526 ℤ (fun i : Fin b => (i, m)))ᵀ = 0 := by
  ext p i
  rw [low, Matrix.diagonal_mul]
  by_cases h : p = (i, m)
  · subst h
    simp
  · simp [IsCoreArithmeticExistsPred526, Matrix.transpose_apply, h]

theorem core_arithmetic_eq_lem_6698 {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k) (b e : ℕ) (v : Fin k) :
    IsCoreArithmeticExistsPred526 ℤ (fun i : Fin b => (i, v)) * F.matrixDef_334 b e = matrixDef_772 (F.node v) b e := by
  ext j n
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, v)]
  · simp [IsCoreArithmeticExistsPred526, WittSubspaceNs1028.matrixDef_334, matrixDef_772]
  · intro c _ hc
    simp [IsCoreArithmeticExistsPred526, hc]
  · simp

end CoreArithmeticNs1226

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

namespace CoreArithmeticNs1226

theorem combinatorics_graph_le_lem_808 (m : Fin k) : F.E.g m = !![1, -(F.node m : ℚ); 0, 1] := by
  rw [F.E.cast m, F.prop_fld_1092 m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ArtinDedekindLSeries.CoreArithmeticNs1810.convexMeasureDef_306, matrixMatrixDef_262]

theorem core_arithmetic_le_lem_1188 (𝔟 : MatrixLinearNs1896 A.M) (b e : ℕ) (m : Fin k) :
    (𝔟.b e).map (matrixMatrixDef_262 ℚ (matrixDef_772 (F.node m) b e)) ≤ 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g m) b := by
  rw [combinatorics_graph_eq_lem_274, ← combinatorics_graph_le_lem_808 F m, matrixMatrixDef_86, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  have hu : IsUnit (matrixDef_736 (F.E.g m) e).det :=
    isUnit_iff_ne_zero.mpr (ConvexMeasureNs2026.MatrixLinearOneNs.det_ne_zero_of_matrix_lem_50 (F.E.det m) e)
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]
  unfold MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10
  exact le_iSup (fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 (F.E.g m) e)).map (trunc ℚ b e)) e

end CoreArithmeticNs1226

open CoreArithmeticNs1226 in
theorem core_arithmetic_le_of_prime_lem_56 (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b e : ℕ) (m : Fin k) :
    primeDef_230 F ℓ 𝔟 b e m ≤ primePrimeDef_34 F ℓ 𝔟 b m :=
  (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone (core_arithmetic_le_lem_1188 F 𝔟 b e m))

open CoreArithmeticNs1226 in
theorem core_arithmetic_le_of_prime_lem_72 (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b e : ℕ) :
    primePrimeDef_6 F ℓ 𝔟 b e ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 (primePrimeDef_34 F ℓ 𝔟 b) := by
  rw [CoreArithmeticNs170.Sub.submodule_eq_lem_2]
  refine Finset.le_inf fun v _ => ?_
  rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18]
  unfold primePrimeDef_6
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_lem_6698]
  exact core_arithmetic_le_of_prime_lem_56 F ℓ 𝔟 b e v

open CoreArithmeticNs1226 in
theorem core_arithmetic_le_of_prime_lem_96 (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b i : ℕ) :
    IsAbsExistsPred384 F ℓ 𝔟 b i ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 (primePrimeDef_34 F ℓ 𝔟 b) := by
  unfold IsAbsExistsPred384
  refine CoreArithmeticNs170.Sub.matrix_linear_le_lem_38 fun v => ?_
  unfold primePrimeDef_34
  refine (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone ?_)
  rw [core_arithmetic_eq_lem_1040]
  exact 𝔟.matrix_le_lem_232 (F.E.det v) _ b

open CoreArithmeticNs1226 CombinatoricsGraphNs650 in
theorem core_arithmetic_le_of_prime_lem_74 (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) {b i : ℕ} (matrix_linear_eq_lem_7622 : b ≤ i) {e' e : ℕ}
    (he : e' + k * b ≤ e) (m : Fin k) :
    (primeDef_230 F ℓ 𝔟 b e' m ⊔ (primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 (IsPolyProdLtPred F b i m) b b)).map
        (matrixCoeffDef_6 (IsPolyProdLtPred2 F b m) b b) ≤
      ((primePrimeDef_6 F ℓ 𝔟 b e ⊔ IsAbsExistsPred384 F ℓ 𝔟 b i) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (low (Fin b) m) ⊥).map
        (matrixDef_168 (Fin b) m) := by
  have hB : (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e')).map (matrixCoeffDef_6 (IsPolyNatDegProdLePred F b m) e' e) ≤ A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e) := by
    refine (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone ?_)
    rw [core_arithmetic_eq_lem_1040]
    refine ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_le_of_nat_deg_lem_2 𝔟.sat.mul fun j hj => ?_
    exact lt_of_le_of_lt (by simpa using Polynomial.natDegree_map_le)
      (nat_deg_lt_lem_14 F b he m j hj)
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  refine sup_le ?_ ?_
  · have h1 : (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e')).map (F.matrixDef_334 b e * matrixCoeffDef_6 (IsPolyNatDegProdLePred F b m) e' e) ≤ primePrimeDef_6 F ℓ 𝔟 b e := by
      unfold primePrimeDef_6
      rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
      exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hB
    have h2 : (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e')).map (F.matrixDef_334 b e * matrixCoeffDef_6 (IsPolyNatDegProdLePred F b m) e' e) ≤
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (low (Fin b) m) ⊥ := by
      rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← Matrix.mul_assoc,
        combinatorics_graph_eq_zero_lem_480 F b he m, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]
    calc (primeDef_230 F ℓ 𝔟 b e' m).map (matrixCoeffDef_6 (IsPolyProdLtPred2 F b m) b b) =
          ((A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e')).map (F.matrixDef_334 b e * matrixCoeffDef_6 (IsPolyNatDegProdLePred F b m) e' e)).map (matrixDef_168 (Fin b) m) := by
          unfold primeDef_230
          rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← Matrix.mul_assoc, combinatorics_graph_eq_lem_5112 F b he m]
      _ ≤ _ := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le_inf (h1.trans le_sup_left) h2)
  · have h1 : ((primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 (polyPrimeDef_2 F i m) b b)).map (IsCoreArithmeticExistsPred526 ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        IsAbsExistsPred384 F ℓ 𝔟 b i :=
      witt_subspace_le_lem_382 m (fun v => (primePrimeDef_34 F ℓ 𝔟 b v).map (matrixCoeffDef_6 (polyPrimeDef_2 F i v) b b))
    have h2 : ((primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 (polyPrimeDef_2 F i m) b b)).map (IsCoreArithmeticExistsPred526 ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (low (Fin b) m) ⊥ := by
      rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_zero_lem_782, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]
    calc ((primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 (IsPolyProdLtPred F b i m) b b)).map (matrixCoeffDef_6 (IsPolyProdLtPred2 F b m) b b) =
          (((primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 (polyPrimeDef_2 F i m) b b)).map
            (IsCoreArithmeticExistsPred526 ℤ (fun j : Fin b => (j, m)))ᵀ).map (matrixDef_168 (Fin b) m) := by
          have hM : matrixDef_168 (Fin b) m * ((IsCoreArithmeticExistsPred526 ℤ (fun j : Fin b => (j, m)))ᵀ * matrixCoeffDef_6 (polyPrimeDef_2 F i m) b b) =
              matrixCoeffDef_6 (IsPolyProdLtPred2 F b m) b b * matrixCoeffDef_6 (IsPolyProdLtPred F b i m) b b := by
            rw [← Matrix.mul_assoc, core_arithmetic_eq_lem_19710, Matrix.one_mul, artin_galois_eq_lem_8186, poly_prod_mem_lem F matrix_linear_eq_lem_7622 m]
          simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_46]
          rw [hM]
      _ ≤ _ := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le_inf (h1.trans le_sup_right) h2)

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470
