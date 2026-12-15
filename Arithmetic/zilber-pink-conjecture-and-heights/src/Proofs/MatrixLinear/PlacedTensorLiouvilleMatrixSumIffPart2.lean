module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixAbsEqPart2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace MatrixLinearNs2830
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section ConvexMeasureNs1594
variable {R : Type} [CommRing R]

theorem matrix_sum_iff_lem_12 {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    arithmeticAction W t x k = ∑ i, t k i • x i := rfl

theorem core_arithmetic_eq_lem_24950 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := PlacedTensorLiouville.core_arithmetic_eq_lem_24950 s t x

theorem core_arithmetic_eq_lem_248 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    arithmeticAction W (1 : Matrix ι ι R) x = x := PlacedTensorLiouville.core_arithmetic_eq_lem_248 x

variable {M : CoreArithmeticNs170.{u} R}

theorem polynomial_rings_iff_lem_6 {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction M.W t x = y := Iff.rfl

theorem matrix_linear_iff_of_matrix_lem {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.tensorLiouvilleDef_10 t).1 ↔ arithmeticAction M.W t x ∈ S.1 := Iff.rfl

theorem matrix_linear_iff_lem_16 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

theorem submodule_iff_lem_2 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem matrix_linear_iff_lem_678 {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.convex_measure_eq_lem_4092 S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem submodule_matrix_sum_eq_lem {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := CoreArithmeticNs170.Sub.ext h

theorem matrix_eq_lem_46 (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := CoreArithmeticNs170.Sub.matrix_eq_lem_46 s t S

theorem matrix_eq_lem [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := CoreArithmeticNs170.Sub.matrix_eq_lem S

theorem matrix_linear_eq_of_matrix_lem_898 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 ?_
  have h0 : arithmeticAction M.W t x = 0 := (Submodule.mem_bot R).1 hx.2
  calc x = arithmeticAction M.W (s * t) x := by rw [h, PlacedTensorLiouville.core_arithmetic_eq_lem_248]
    _ = 0 := by rw [PlacedTensorLiouville.core_arithmetic_eq_lem_24950, h0, map_zero]

theorem matrix_le_lem_226 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  CoreArithmeticNs170.Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)

theorem matrix_linear_le_of_matrix_lem_54 (N : CoreArithmeticNs3730.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toCoreArithmeticNs170.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  classical
  have hk : (⊥ : N.toCoreArithmeticNs170.Sub κ).tensorLiouvilleDef_10 t = ⊥ := by
    simpa using matrix_linear_eq_of_matrix_lem_898 (M := N.toCoreArithmeticNs170) h (⊤ : N.toCoreArithmeticNs170.Sub ι)
  have hY : (Y.map t).tensorLiouvilleDef_10 t = Y := by rw [CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, hk, sup_bot_eq]
  have h1 := N.rel_map t X (Y.map t)
  have h2 := N.rel_map (1 : Matrix κ κ R) (X.map t) (Y.map t)
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] at h2
  rw [← h2, h1, hY]

theorem matrix_le_lem_220 {N : ConvexMeasureNs826.{u} R} (S : N.Sub ι) : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 S := ENNReal.toReal_nonneg

theorem matrix_le_lem_96 {N : ConvexMeasureNs826.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := N) (S.map t) ≤ ConvexMeasureNs826.matrixLinearDef_900 S := ConvexMeasureNs826.matrix_le_lem_96 t S

theorem matrix_linear_prop_of_matrix_lem_90 {N : ConvexMeasureNs826.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := N) (S.map t) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have e := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t S
  rw [matrix_linear_eq_of_matrix_lem_898 (M := N.toCoreArithmeticNs170) h S, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero] at e
  exact e.symm

end ConvexMeasureNs1594

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_312 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (s * t) = matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem matrix_inj_exists_lem_8 [DecidableEq ι] : matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_of_inj_lem [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * matrixMatrixDef_262 ℚ g = 1 := by
  classical
  have IsConvexMeasureExistsPred82 : LinearIndependent ℤ (matrixMatrixDef_262 ℚ g).col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : g.mulVec c = g.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, matrixMatrixDef_262, zsmul_eq_mul, Pi.zero_apply] at hk
      exact_mod_cast
        (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hk : ((g.mulVec c k : ℤ) : ℚ) = 0)
    exact fun i => congrFun (hg h0) i
  have hQ : Function.Injective (matrixMatrixDef_262 ℚ g).mulVec :=
    Matrix.mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 IsConvexMeasureExistsPred82)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (matrixMatrixDef_262 ℚ g))
    (LinearMap.ker_eq_bot.2 fun x y hxy => hQ (by simpa [Matrix.toLin'_apply] using hxy))
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' (matrixMatrixDef_262 ℚ g), ← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_id]

variable {A : MatrixLinearNs110}
open MatrixLinearNs110

theorem matrix_inj_eq_lem_38 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 s (IsAbsExistsPred156 t S) = IsAbsExistsPred156 (s * t) S := by
  simp only [MatrixLinearNs110.IsAbsExistsPred156, CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_eq_lem_312]

theorem matrix_linear_eq_of_matrix_inj_lem_4 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 g S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  classical exact (matrix_eq_of_inj_lem hg).elim fun _ hs => matrix_linear_prop_of_matrix_lem_90 hs S

theorem matrix_linear_eq_zero_of_matrix_lem_10 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 t S = 0 := by simp [MatrixLinearNs110.logPrimeSumDef_10, MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 _ h S]

theorem log_prime_prop_lem {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h ℓ) zero_le

theorem matrix_linear_le_of_matrix_lem_74 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 (s * t) S ≤ A.logPrimeSumDef_10 s (IsAbsExistsPred156 t S) + A.logPrimeSumDef_10 t S := by
  unfold MatrixLinearNs110.logPrimeSumDef_10
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (MatrixLinearNs110.witt_subspace_le_of_matrix_lem_42 ℓ s t S) zero_le

private theorem core_arithmetic_eq_lem_12282 (R : Type) [CommRing R] {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    matrixDef_274 R e * matrixDef_274 R e.symm = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i')]
  · simp [matrixDef_274, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [matrixDef_274, Ne.symm hk]
  · simp

theorem matrix_linear_eq_zero_of_matrix_lem_98 (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = matrixDef_274 ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.ConvexMeasureNs846 κ (IsAbsExistsPred156 t S) a c X y) :
    A.logPrimeSumDef_10 t S = 0 ∧ A.ConvexMeasureNs846 ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  subst ht
  refine ⟨matrix_linear_eq_zero_of_matrix_lem_10 (core_arithmetic_eq_lem_12282 ℤ e) S, ?_⟩
  have hc : matrixMatrixDef_262 ℚ (matrixDef_274 ℤ e.symm) = matrixDef_274 ℚ e.symm := by
    ext k i; simp only [matrixMatrixDef_262, matrixDef_274, Matrix.map_apply]; split_ifs <;> simp
  have hS : MatrixLinearNs110.combinatoricsGraphDef_24 e (IsAbsExistsPred156 (matrixDef_274 ℤ e.symm) S) = S := by
    show CoreArithmeticNs170.Sub.map (matrixDef_274 ℚ e) (CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (matrixDef_274 ℤ e.symm)) S) = S
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, hc, core_arithmetic_eq_lem_12282, CoreArithmeticNs170.Sub.matrix_eq_lem]
  exact hS ▸ h.combinatoricsGraphDef_24 e

end MatrixLinearNs2830
end PlacedTensorLiouville
