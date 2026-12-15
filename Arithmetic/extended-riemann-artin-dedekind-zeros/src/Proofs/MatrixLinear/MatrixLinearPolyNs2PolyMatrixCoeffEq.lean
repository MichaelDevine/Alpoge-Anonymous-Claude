module
public import Proofs.CoreArithmetic.MatrixLinearNs760MatrixCoeff10
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760.MatrixLinearPolyNs2
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.MatrixLinearNs760

section Poly
variable {K : Type} [Field K]

private def IsMatrixCoeffEqZeroPred (w : K[X]) (e R N : ℕ) : Matrix (Fin N) (Fin (2 * R) × Fin e) K :=
  fun k p => (X ^ (p.2 : ℕ) * w ^ (p.1 : ℕ)).coeff k

private theorem coeff_eq_zero_of_witt_prime_lem {w : K[X]} {e : ℕ} (hw : X ^ e ∣ w) (r j k : ℕ) (hk : k < e * j + r) :
    (X ^ r * w ^ j).coeff k = 0 := by
  have h : X ^ (e * j + r) ∣ X ^ r * w ^ j := by
    rw [pow_add, pow_mul, mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hw j)
  exact (Polynomial.X_pow_dvd_iff.mp h) k hk

private theorem coeff_eq_lem_1006 (w₀ : K[X]) (e r j : ℕ) :
    (X ^ r * (X ^ e * w₀) ^ j).coeff (e * j + r) = w₀.coeff 0 ^ j := by
  have : X ^ r * (X ^ e * w₀) ^ j = w₀ ^ j * X ^ (e * j + r) := by ring
  have h := Polynomial.coeff_mul_X_pow (w₀ ^ j) (e * j + r) 0
  rw [zero_add] at h
  rw [this, h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]

private theorem coeff_eq_of_nat_deg_sum_lem (u p : K[X]) {d : ℕ} (hp : p.natDegree < d) (l : ℕ) :
    ∑ m : Fin d, (u * X ^ (m : ℕ)).coeff l * p.coeff m = (u * p).coeff l := by
  conv_rhs => rw [p.as_sum_range' d hp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, Polynomial.coeff_C_mul, mul_comm]

private theorem matrix_linear_dvd_lem_26 {F G h_step_hyp_3086 : K[X]} {N : ℕ} (hinv : X ^ N ∣ h_step_hyp_3086 * F - 1) (r n i : ℕ) (hi : i < n) :
    X ^ N ∣ X ^ r * h_step_hyp_3086 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * h_step_hyp_3086) ^ i := by
  obtain ⟨m, hm, hn⟩ : ∃ m, n - 1 - i = m ∧ n - 1 = i + m := ⟨n - 1 - i, rfl, by omega⟩
  have : X ^ r * h_step_hyp_3086 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * h_step_hyp_3086) ^ i =
      X ^ r * G ^ i * h_step_hyp_3086 ^ i * ((h_step_hyp_3086 * F) ^ m - 1 ^ m) := by
    rw [hm, hn]; ring
  rw [this]
  exact Dvd.dvd.mul_left (hinv.trans (sub_dvd_pow_sub_pow _ _ _)) _

end Poly

section Inv
variable {K : Type} [Field K]

private def matrixLinearDef_1390 (e R : ℕ) : Fin (2 * R) × Fin e ≃ Fin (2 * (e * R)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem matrix_linear_eq_lem_11016 (e R : ℕ) (p : Fin (2 * R) × Fin e) :
    ((matrixLinearDef_1390 e R p : Fin (2 * (e * R))) : ℕ) = e * p.1 + p.2 := by
  simp [matrixLinearDef_1390, finProdFinEquiv]
  ring

private theorem matrix_eq_of_coeff_lem (w₀ : K[X]) (hw₀ : w₀.coeff 0 ≠ 0) (e R : ℕ) :
    ∃ Ψ : Matrix (Fin (2 * R) × Fin e) (Fin (2 * (e * R))) K,
      Ψ * IsMatrixCoeffEqZeroPred (X ^ e * w₀) e R (2 * (e * R)) = 1 := by
  classical
  set σ := matrixLinearDef_1390 e R
  set Φ' : Matrix (Fin (2 * (e * R))) (Fin (2 * (e * R))) K :=
    (IsMatrixCoeffEqZeroPred (X ^ e * w₀) e R (2 * (e * R))).submatrix id σ.symm with h_step_hyp_48670
  have h_eq_hyp_6180 : Φ'.IsLowerTriangular := by
    intro i k hik
    have hik' : (i : ℕ) < e * (σ.symm k).1 + (σ.symm k).2 := by
      have := matrix_linear_eq_lem_11016 e R (σ.symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hik
    exact coeff_eq_zero_of_witt_prime_lem (dvd_mul_right _ _) _ _ _ hik'
  have diff_det_eq_of_matrix_lem_6 : IsUnit Φ'.det := by
    rw [Matrix.det_of_isLowerTriangular _ h_eq_hyp_6180, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hi := matrix_linear_eq_lem_11016 e R (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    show (X ^ ((σ.symm i).2 : ℕ) * (X ^ e * w₀) ^ ((σ.symm i).1 : ℕ)).coeff i ≠ 0
    rw [hi, coeff_eq_lem_1006]
    exact pow_ne_zero _ hw₀
  refine ⟨Φ'⁻¹.submatrix σ (Equiv.refl _), ?_⟩
  have hΦ : IsMatrixCoeffEqZeroPred (X ^ e * w₀) e R (2 * (e * R)) = Φ'.submatrix (Equiv.refl _) σ := by
    ext k p; simp [h_step_hyp_48670]
  rw [hΦ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, Matrix.submatrix_one_equiv]

end Inv

section Lattice
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem matrix_linear_iff_lem_362 {J : Type} [Fintype J] (A : J → M.Sub Unit) (B : M.Sub J) :
    B ≤ sum_eq_of_has_deriv_lem A ↔ ∀ j, ∀ y ∈ B.1, (fun _ : Unit => y j) ∈ (A j).1 := by
  unfold sum_eq_of_has_deriv_lem
  rw [le_iInf_iff]
  refine forall_congr' fun j => ?_
  constructor
  · intro h y hy
    have := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mp (CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp h hy)
    convert this using 1
    funext u
    erw [matrix_sum_iff_lem_12]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp
  · intro h
    refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.mpr fun y hy => CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mpr ?_
    convert h y hy using 1
    funext u
    erw [matrix_sum_iff_lem_12]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp

private theorem matrix_linear_le_lem_774 {w : K[X]} {e R : ℕ} (hw : X ^ e ∣ w) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ)))
    (A : Fin e → M.Sub (Fin (2 * R))) (hA : ∀ r, A r ≤ matrixDef_52 (v r) R) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A).map (IsMatrixCoeffEqZeroPred w e R (2 * (e * R))) ≤ matrixDef_52 u (e * R) := by
  unfold matrixDef_52
  rw [matrix_linear_iff_lem_362]
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hy
  have hxs : ∀ p : Fin (2 * R) × Fin e, (fun _ : Unit => x p) ∈ ((v p.2).step ((R : ℝ) - ((p.1 : ℕ) : ℝ))).1 := by
    intro p
    have h1 := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.mp hx p.2
    have h2 := (matrix_linear_iff_lem_362 _ _).mp (hA p.2) p.1 _ h1
    simpa using h2
  have : (fun _ : Unit => arithmeticAction M.W (IsMatrixCoeffEqZeroPred w e R (2 * (e * R))) x k) =
      ∑ p, IsMatrixCoeffEqZeroPred w e R (2 * (e * R)) k p • (fun _ : Unit => x p) := by
    funext t
    rw [matrix_sum_iff_lem_12, Finset.sum_apply]
    rfl
  rw [this]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : (k : ℕ) < e * p.1 + p.2
  · have : IsMatrixCoeffEqZeroPred w e R (2 * (e * R)) k p = 0 := coeff_eq_zero_of_witt_prime_lem hw _ _ _ hp
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp (hvu p.1 p.1.2 p.2 k k.2 (not_lt.mp hp)) (hxs p)

end Lattice

section ConvexMeasureNs280
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem matrix_eq_lem_2952 : matrixDef_26 ((0 : K) : OnePoint K) = 1 := by
  simp [matrixDef_26, Matrix.one_fin_two]

private theorem matrix_det_coeff_ne_zero_lem (n : ℕ) : matrixDef_736 (1 : Matrix (Fin 2) (Fin 2) K) n = 1 := by
  ext i j
  simp [matrixDef_736, matrixMatrixDef_274, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem matrix_coeff_nat_deg_lt_lem (n : ℕ) : matrixCoeffDef_6 (1 : K[X]) n n = 1 := by
  ext i j
  simp [matrixCoeffDef_6, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem core_arithmetic_le_lem_6840 (a : ConvexMeasureNs1988 M) (n : ℕ) : a n ≤ a.IsMatrixProdNeZeroPred n := by
  unfold ConvexMeasureNs1988.IsMatrixProdNeZeroPred
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le (fun i => i.elim0) (le_iSup_of_le (fun i => i.elim0) le_rfl)))
  simp [matrix_coeff_nat_deg_lt_lem]

private def matrixCoeffDef (w : K[X]) (e R : ℕ) (r : Fin e) : Matrix (Fin (2 * (e * R))) (Fin (2 * R)) K :=
  fun k j => (X ^ (r : ℕ) * w ^ (j : ℕ)).coeff k

private theorem coeff_eq_lem_364 (w : K[X]) {e R : ℕ} (hw : X ^ e ∣ w) (r : Fin e) (n : ℕ)
    (k : Fin (2 * (e * R))) (i : Fin n) :
    (matrixCoeffDef w e R r * trunc K (2 * R) n) k i =
      (X ^ (r : ℕ) * w ^ (i : ℕ)).coeff k := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2 * R
  · rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun j hj => by
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [trunc, this])]
    simp [trunc, matrixCoeffDef]
  · rw [Fintype.sum_eq_zero _ (fun j => by
      have : (j : ℕ) ≠ i := by omega
      simp [trunc, this])]
    refine (coeff_eq_zero_of_witt_prime_lem hw _ _ _ ?_).symm
    have := k.2
    nlinarith

end ConvexMeasureNs280

section h_step_hyp_55158
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem coeff_nat_deg_eq_lem_14 {F G h_step_hyp_3086 : K[X]} {N : ℕ} (hinv : X ^ N ∣ h_step_hyp_3086 * F - 1) (r n : ℕ)
    (k : Fin N) (i : Fin n) :
    (trunc K N ((X ^ r * h_step_hyp_3086 ^ (n - 1)).natDegree + (natDegDef_16 F G * (n - 1) + 1)) *
      (matrixCoeffDef_6 (X ^ r * h_step_hyp_3086 ^ (n - 1)) (natDegDef_16 F G * (n - 1) + 1)
        ((X ^ r * h_step_hyp_3086 ^ (n - 1)).natDegree + (natDegDef_16 F G * (n - 1) + 1)) * matrixCoeffDef_10 F G (natDegDef_16 F G) n)) k i =
      (X ^ r * (G * h_step_hyp_3086) ^ (i : ℕ)).coeff k := by
  set u := X ^ r * h_step_hyp_3086 ^ (n - 1) with hu
  set d := natDegDef_16 F G * (n - 1) + 1 with hd
  set p := G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) with hp
  have hpd : p.natDegree < d := by
    have hG : G.natDegree ≤ natDegDef_16 F G := le_max_right _ _
    have hF : F.natDegree ≤ natDegDef_16 F G := le_max_left _ _
    have hi : (i : ℕ) + (n - 1 - i) = n - 1 := by omega
    calc p.natDegree ≤ (i : ℕ) * G.natDegree + (n - 1 - i) * F.natDegree :=
          Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
      _ ≤ (i : ℕ) * natDegDef_16 F G + (n - 1 - i) * natDegDef_16 F G :=
          add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hF)
      _ = natDegDef_16 F G * (n - 1) := by rw [← add_mul, hi, mul_comm]
      _ < d := Nat.lt_succ_self _
  have hcong : (u * p).coeff k = (X ^ r * (G * h_step_hyp_3086) ^ (i : ℕ)).coeff k := by
    have h := Polynomial.X_pow_dvd_iff.mp (matrix_linear_dvd_lem_26 (G := G) hinv r n i i.2) k k.2
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    exact h
  rw [← hcong, Matrix.mul_apply]
  by_cases hk : (k : ℕ) < u.natDegree + d
  · rw [Fintype.sum_eq_single ⟨k, hk⟩ (fun l hl => by
      have : (k : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp [trunc, this])]
    simp only [trunc, ite_true, one_mul, Matrix.mul_apply]
    rw [← coeff_eq_of_nat_deg_sum_lem u p hpd]
    rfl
  · rw [Fintype.sum_eq_zero _ (fun l => by
      have : (k : ℕ) ≠ l := by omega
      simp [trunc, this])]
    refine (Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
    calc (u * p).natDegree ≤ u.natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ < u.natDegree + d := by omega
      _ ≤ k := not_lt.mp hk

end h_step_hyp_55158

section h_step_hyp_41806
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem matrix_linear_le_lem_1330 (𝔟 : MatrixLinearNs1896 M) {F G h_step_hyp_3086 : K[X]} {e R : ℕ} (hw : X ^ e ∣ G * h_step_hyp_3086)
    (hinv : X ^ (2 * (e * R)) ∣ h_step_hyp_3086 * F - 1) (r : Fin e) :
    (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 ((0 : K) : OnePoint K)) (2 * R)).map (matrixCoeffDef (G * h_step_hyp_3086) e R r) ≤
      (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 ((0 : K) : OnePoint K)) (2 * (e * R)) := by
  simp only [MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10, matrix_eq_lem_2952, matrix_det_coeff_ne_zero_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  rw [ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun n => ?_
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  set u := X ^ (r : ℕ) * h_step_hyp_3086 ^ (n - 1) with hu
  set d := natDegDef_16 F G * (n - 1) + 1 with hd
  refine le_trans ?_ (le_iSup _ (u.natDegree + d))
  have h1 : ((𝔟.b n).map (matrixCoeffDef_10 F G (natDegDef_16 F G) n)).map (matrixCoeffDef_6 u d (u.natDegree + d)) ≤
      (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).b (u.natDegree + d) := by
    refine le_trans ?_ (core_arithmetic_le_lem_6840 (IsNatDegLePred26 F G (natDegDef_16 F G) 𝔟.b) _)
    unfold IsNatDegLePred26
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl))
  refine le_trans ?_ (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h1)
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  rw [Matrix.mul_assoc]
  refine le_of_eq (congrArg (fun t => CoreArithmeticNs170.Sub.map t (𝔟.b n)) ?_)
  ext k i
  rw [coeff_eq_lem_364 _ hw]
  exact (coeff_nat_deg_eq_lem_14 (G := G) hinv (r : ℕ) n k i).symm

end h_step_hyp_41806

section Main
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem matrix_linear_le_lem_304 (w : K[X]) {e R : ℕ} (A : Fin e → M.Sub (Fin (2 * R))) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A).map (IsMatrixCoeffEqZeroPred w e R (2 * (e * R))) ≤
      Finset.univ.sup fun r => (A r).map (matrixCoeffDef w e R r) := by
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp hy
  have hsum : arithmeticAction M.W (IsMatrixCoeffEqZeroPred w e R (2 * (e * R))) x =
      ∑ r, arithmeticAction M.W (matrixCoeffDef w e R r) (fun j => x (j, r)) := by
    funext k
    rw [matrix_sum_iff_lem_12, Finset.sum_apply]
    simp only [matrix_sum_iff_lem_12]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hle : (A r).map (matrixCoeffDef w e R r) ≤ Finset.univ.sup fun r => (A r).map (matrixCoeffDef w e R r) :=
    Finset.le_sup (f := fun r => (A r).map (matrixCoeffDef w e R r)) (Finset.mem_univ r)
  exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp hle (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨_, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.mp hx r, rfl⟩)

private theorem core_arithmetic_eq_lem_24 {F G : K[X]} {e : ℕ}
    (hψ : coeffDef_78 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (he : valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) = e)
    (he0 : e ≠ 0) :
    F.coeff 0 ≠ 0 ∧ ∃ G' : K[X], G = X ^ e * G' ∧ G'.coeff 0 ≠ 0 := by
  have hF : F.eval 0 ≠ 0 := by
    intro h
    simp [coeffDef_78, artin_galois_eq_lem_56, h] at hψ
  rw [hψ] at he
  simp [valPrimeSpectrumDef_6, convexMeasureDef_430] at he
  refine ⟨by rwa [Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  have hG : G ≠ 0 := by
    rintro rfl
    simp at he
    exact he0 he.symm
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  simp only [map_zero, sub_zero, he] at hq hnd
  exact ⟨q, hq, fun h => hnd (Polynomial.X_dvd_iff.mpr h)⟩

private theorem matrix_eq_lem_16 {F : K[X]} (hF : F.coeff 0 ≠ 0) (N : ℕ) : ∃ h_step_hyp_3086 : K[X], X ^ N ∣ h_step_hyp_3086 * F - 1 := by
  have h : IsCoprime (X : K[X]) F :=
    (Polynomial.irreducible_X).coprime_iff_not_dvd.mpr fun h => hF (Polynomial.X_dvd_iff.mp h)
  obtain ⟨a, b, hab⟩ := h.pow_left (m := N)
  exact ⟨b, -a, by linear_combination hab⟩

end Main

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {F G : K[X]} {𝔟 : MatrixLinearNs1896 M}

theorem matrix_linear_prop_of_coprime_sum_lem (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (hψ : coeffDef_78 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    {e : ℕ} (he : valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) = e) (R : ℕ) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ))) :
    ∑ r : Fin e, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 ((0 : K) : OnePoint K)) (2 * R) ⊓ matrixDef_52 (v r) R) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 ((0 : K) : OnePoint K)) (2 * (e * R)) ⊓ matrixDef_52 u (e * R)) := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ENNReal.toReal_nonneg
  obtain ⟨hF, G', hG', h_ne_zero_hyp_712⟩ := core_arithmetic_eq_lem_24 hψ he he0.ne'
  obtain ⟨h_step_hyp_3086, hinv⟩ := matrix_eq_lem_16 hF (2 * (e * R) + 1)
  have hinv' : X ^ (2 * (e * R)) ∣ h_step_hyp_3086 * F - 1 := (pow_dvd_pow X (Nat.le_succ _)).trans hinv
  have h_coeff_ne_zero_hyp_18 : h_step_hyp_3086.coeff 0 ≠ 0 := by
    have h := Polynomial.X_pow_dvd_iff.mp hinv 0 (Nat.succ_pos _)
    rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero, sub_eq_zero] at h
    exact left_ne_zero_of_mul_eq_one h
  set w₀ := G' * h_step_hyp_3086 with h_step_hyp_44240
  have hw : G * h_step_hyp_3086 = X ^ e * w₀ := by rw [hG', h_step_hyp_44240]; ring
  have hw₀ : w₀.coeff 0 ≠ 0 := by
    rw [h_step_hyp_44240, Polynomial.mul_coeff_zero]
    exact mul_ne_zero h_ne_zero_hyp_712 h_coeff_ne_zero_hyp_18
  obtain ⟨Ψ, hΨ⟩ := matrix_eq_of_coeff_lem w₀ hw₀ e R
  set A : Fin e → M.Sub (Fin (2 * R)) := fun r => 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 ((0 : K) : OnePoint K)) (2 * R) ⊓ matrixDef_52 (v r) R
    with hA
  set Φ := IsMatrixCoeffEqZeroPred (X ^ e * w₀) e R (2 * (e * R)) with hΦ
  have h_step_hyp_7594 : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A).map Φ ≤ matrixDef_52 u (e * R) :=
    matrix_linear_le_lem_774 (dvd_mul_right _ _) v u hvu A fun r => inf_le_right
  have h_eq_hyp_5496 : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A).map Φ ≤
      (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 ((0 : K) : OnePoint K)) (2 * (e * R)) := by
    refine (matrix_linear_le_lem_304 _ A).trans (Finset.sup_le fun r _ => ?_)
    refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans ?_
    have := matrix_linear_le_lem_1330 𝔟 (h_step_hyp_3086 := h_step_hyp_3086) (by rw [hw]; exact dvd_mul_right _ _) hinv' r
    rwa [hw] at this
  calc ∑ r, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (A r) = ConvexMeasureNs826.matrixLinearDef_900 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A : M.Sub (Fin (2 * R) × Fin e)) := (ConvexMeasureNs826.card_sum_eq_lem_26 A).symm
    _ = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (((CoreArithmeticNs170.Sub.coreArithmeticDef_34 A).map Φ).map Ψ) := by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, hΨ, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 A).map Φ) := ConvexMeasureNs826.matrix_le_lem_96 _ _
    _ ≤ _ := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_inf h_eq_hyp_5496 h_step_hyp_7594)

end ArtinDedekindLSeries.MatrixLinearNs760.MatrixLinearPolyNs2
