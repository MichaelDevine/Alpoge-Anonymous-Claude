module
public import Proofs.CoreArithmetic.FieldCoreArithmetic1148

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem core_arithmetic_eq_lem_16334 {K : Type} [Field K] {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) :
    trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem core_arithmetic_lt_of_sum_lem_6 {K : Type} [Field K] (e i : ℕ) (b : K) (f : ℕ → K) :
    ∑ k : Fin e, (if i = (k : ℕ) then b else 0) * f k = if i < e then b * f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if i = k then b else 0) * f k) e]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem core_arithmetic_eq_of_matrix_lem_880 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    matrixDef_736 g (e + 1) * trunc K (e + 1) e = matrixDef_328 (g 1 0) (g 1 1) e * matrixDef_736 g e := by
  ext i j
  have hj : (j : ℕ) < e := j.2
  set p : Polynomial K := matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j) with hp
  have hL : (matrixDef_736 g (e + 1) * trunc K (e + 1) e) i j = (matrixMatrixDef_274 g 1 * p).coeff i := by
    simp only [Matrix.mul_apply, trunc]
    rw [Finset.sum_eq_single (Fin.castSucc j)]
    · have he : e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 := by omega
      simp only [matrixDef_736, Fin.val_castSucc, ite_true, mul_one, he, pow_succ, hp]
      ring_nf
    · intro k _ hk
      have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
      simp [this]
    · simp
  have IsPolyCoeffNatDegLePred6 : p.natDegree ≤ e - 1 := by
    have h0 : (matrixMatrixDef_274 g 0).natDegree ≤ 1 := by
      unfold matrixMatrixDef_274; compute_degree
    have h1 : (matrixMatrixDef_274 g 1).natDegree ≤ 1 := by
      unfold matrixMatrixDef_274; compute_degree
    calc p.natDegree ≤ (matrixMatrixDef_274 g 0 ^ (j : ℕ)).natDegree + (matrixMatrixDef_274 g 1 ^ (e - 1 - j)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (j : ℕ) * 1 + (e - 1 - j) * 1 :=
          add_le_add (Polynomial.natDegree_pow_le_of_le _ h0) (Polynomial.natDegree_pow_le_of_le _ h1)
      _ = e - 1 := by omega
  have hR : (matrixDef_328 (g 1 0) (g 1 1) e * matrixDef_736 g e) i j =
      (∑ k : Fin e, (if (i : ℕ) = (k : ℕ) + 1 then g 1 0 else 0) * p.coeff k) +
        ∑ k : Fin e, (if (i : ℕ) = (k : ℕ) then g 1 1 else 0) * p.coeff k := by
    simp only [Matrix.mul_apply, matrixDef_328, matrixDef_736, add_mul, Finset.sum_add_distrib, hp]
  rw [hL, hR, core_arithmetic_lt_of_sum_lem_6 e i (g 1 1) (fun k => p.coeff k)]
  have matrixLinearDef_1242 : matrixMatrixDef_274 g 1 = Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1) := rfl
  rw [matrixLinearDef_1242, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have h_mem_hyp_2252 : (if (i : ℕ) < e then g 1 1 * p.coeff i else 0) = g 1 1 * p.coeff i := by
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [h_mem_hyp_2252]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with matrix_linear_eq_zero_lem_1390 | h_step_hyp_37166
  · rw [matrix_linear_eq_zero_lem_1390, Polynomial.coeff_X_mul_zero, mul_zero]
    exact (Finset.sum_eq_zero fun k _ => by simp).symm
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
    rw [hn, Polynomial.coeff_X_mul]
    have coeff_ne_zero_of_val_lem : n < e := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨n, coeff_ne_zero_of_val_lem⟩]
    · simp
    · intro k _ hk
      have : n ≠ (k : ℕ) := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp

theorem core_arithmetic_eq_of_matrix_det_lem_8 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q e : ℕ) :
    matrixMatrixDef_86 g q (e + 1) * matrixDef_328 (g 1 0) (g 1 1) e = matrixMatrixDef_86 g q e := by
  have h1 : IsUnit (matrixDef_736 g (e + 1)).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg (e + 1))
  have h0 : IsUnit (matrixDef_736 g e).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 hg e)
  have key : (matrixDef_736 g (e + 1))⁻¹ * matrixDef_328 (g 1 0) (g 1 1) e = trunc K (e + 1) e * (matrixDef_736 g e)⁻¹ := by
    calc (matrixDef_736 g (e + 1))⁻¹ * matrixDef_328 (g 1 0) (g 1 1) e
        = (matrixDef_736 g (e + 1))⁻¹ * matrixDef_328 (g 1 0) (g 1 1) e * (matrixDef_736 g e * (matrixDef_736 g e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (matrixDef_736 g (e + 1))⁻¹ * (matrixDef_328 (g 1 0) (g 1 1) e * matrixDef_736 g e) * (matrixDef_736 g e)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (matrixDef_736 g (e + 1))⁻¹ * (matrixDef_736 g (e + 1) * trunc K (e + 1) e) * (matrixDef_736 g e)⁻¹ := by
          rw [core_arithmetic_eq_of_matrix_lem_880]
      _ = trunc K (e + 1) e * (matrixDef_736 g e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold matrixMatrixDef_86
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, core_arithmetic_eq_lem_16334 (Or.inr (Nat.le_succ e))]

theorem convex_measure_eq_lem_1180 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (matrixMatrixDef_86 (matrixDef_26 s) q e) = (S.tensorLiouvilleDef_10 (matrixDef_736 (matrixDef_26 s) e)).map (trunc K q e) := by
  have hu : IsUnit (matrixDef_736 (matrixDef_26 s) e).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 (by rw [det_ne_zero_lem_108]; exact one_ne_zero) e)
  unfold matrixMatrixDef_86
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem mono_eq_of_zmod_lem (𝔟 : MatrixLinearNs1896 M) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) :
    Monotone fun e => (Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 x) q e) := by
  have hg : (matrixDef_26 x).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := Z.core_arithmetic_le_lem_3256 𝔟 ((matrixDef_26 x) 1 0) ((matrixDef_26 x) 1 1) e
  calc (Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 x) q e)
      = ((Z.coreArithmeticDef_2066 𝔟 e).map (matrixDef_328 ((matrixDef_26 x) 1 0) ((matrixDef_26 x) 1 1) e)).map
          (matrixMatrixDef_86 (matrixDef_26 x) q (e + 1)) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_of_matrix_det_lem_8 hg]
    _ ≤ (Z.coreArithmeticDef_2066 𝔟 (e + 1)).map (matrixMatrixDef_86 (matrixDef_26 x) q (e + 1)) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hmul

theorem convex_measure_le_of_zmod_lem_164 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) :
    Z.zmodZmodDef_112 𝔟 x q ≤ (Z.coreArithmeticDef_2102 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 x) q := by
  refine iSup_le fun e => ?_
  rw [convex_measure_eq_lem_1180]
  unfold MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10
  exact le_iSup_of_le e (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ((Z.core_arithmetic_le_lem_3686 h).2.2.2 e)))

theorem tendsto_eq_of_zmod_lem_4 (𝔟 : MatrixLinearNs1896 M) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) :
    Filter.Tendsto (fun e => ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 x) q e)))
      Filter.atTop (nhds (ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q))) := by
  have hmono := Z.mono_eq_of_zmod_lem 𝔟 x q
  have hle : ∀ e, (Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 x) q e) ≤ Z.zmodZmodDef_112 𝔟 x q :=
    fun e => le_iSup (fun e => (Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 x) q e)) e
  obtain ⟨b, hb, ht⟩ := ConvexMeasureNs826.tendsto_exists_of_mono_lem_10 _ hmono ⟨ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q), by
    rintro _ ⟨e, rfl⟩; exact ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (hle e)⟩
  have h1 : ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q) ≤ ConvexMeasureNs826.matrixLinearDef_900 b := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (iSup_le hb)
  have h2 : ConvexMeasureNs826.matrixLinearDef_900 b ≤ ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q) :=
    le_of_tendsto' ht fun e => ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (hle e)
  rwa [le_antisymm h2 h1] at ht

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
