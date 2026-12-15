module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixAbsEq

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
    (x : ι → W) : arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := by
  funext m
  simp only [matrix_sum_iff_lem_12, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem core_arithmetic_eq_lem_248 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    arithmeticAction W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [matrix_sum_iff_lem_12, Matrix.one_apply]

variable {M : CoreArithmeticNs170.{u} R}

theorem polynomial_rings_iff_lem_6 {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction M.W t x = y := Submodule.mem_map

theorem matrix_linear_iff_of_matrix_lem {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.tensorLiouvilleDef_10 t).1 ↔ arithmeticAction M.W t x ∈ S.1 := Submodule.mem_comap

theorem matrix_linear_iff_lem_16 {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem submodule_iff_lem_2 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem matrix_linear_iff_lem_678 {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.convex_measure_eq_lem_4092 S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem submodule_matrix_sum_eq_lem {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem matrix_eq_lem_46 (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine submodule_matrix_sum_eq_lem fun z => ?_
  simp only [polynomial_rings_iff_lem_6, core_arithmetic_eq_lem_24950]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem matrix_eq_lem [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine submodule_matrix_sum_eq_lem fun z => ?_
  simp only [polynomial_rings_iff_lem_6, core_arithmetic_eq_lem_248]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem matrix_linear_eq_of_matrix_lem_898 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = ⊥ := by
  refine submodule_matrix_sum_eq_lem fun x => ?_
  rw [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, submodule_iff_lem_2]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← core_arithmetic_eq_lem_248 (R := R) x, ← h, core_arithmetic_eq_lem_24950, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem matrix_le_lem_226 [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  submodule_matrix_sum_eq_lem fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => submodule_iff_lem_2.2 rfl, fun _ => S.1.zero_mem⟩

theorem matrix_linear_le_of_matrix_lem_54 (N : CoreArithmeticNs3730.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toCoreArithmeticNs170.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.convex_measure_le_of_mono_lem s (X.map t) (Y.map t)
  rwa [matrix_eq_lem_46, matrix_eq_lem_46, h, matrix_eq_lem, matrix_eq_lem] at this

theorem matrix_le_lem_220 {N : ConvexMeasureNs826.{u} R} (S : N.Sub ι) : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 S := ENNReal.toReal_nonneg

theorem matrix_le_lem_96 {N : ConvexMeasureNs826.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := N) (S.map t) ≤ ConvexMeasureNs826.matrixLinearDef_900 S := by
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t S]
  exact le_add_of_nonneg_right (matrix_le_lem_220 _)

theorem matrix_linear_prop_of_matrix_lem_90 {N : ConvexMeasureNs826.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (M := N) (S.map t) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t S, matrix_linear_eq_of_matrix_lem_898 h, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

end ConvexMeasureNs1594

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_312 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 ℚ (s * t) = matrixMatrixDef_262 ℚ s * matrixMatrixDef_262 ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem matrix_inj_exists_lem_8 [DecidableEq ι] : matrixMatrixDef_262 ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_of_inj_lem [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * matrixMatrixDef_262 ℚ g = 1 := by
  have diff_det_eq_of_matrix_lem_6 : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact core_arithmetic_eq_lem_15176 (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (matrixMatrixDef_262 ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast diff_det_eq_of_matrix_lem_6
  refine ⟨(matrixMatrixDef_262 ℚ (g.transpose * g))⁻¹ * matrixMatrixDef_262 ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← matrix_eq_lem_312, Matrix.nonsing_inv_mul _ hunit]

variable {A : MatrixLinearNs110}
open MatrixLinearNs110

theorem matrix_inj_eq_lem_38 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : IsAbsExistsPred156 s (IsAbsExistsPred156 t S) = IsAbsExistsPred156 (s * t) S := by
  rw [IsAbsExistsPred156, IsAbsExistsPred156, IsAbsExistsPred156, matrix_eq_lem_46, matrix_eq_lem_312]

theorem matrix_linear_eq_of_matrix_inj_lem_4 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 g S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  classical
  obtain ⟨s, hs⟩ := matrix_eq_of_inj_lem hg
  exact matrix_linear_prop_of_matrix_lem_90 hs S

theorem matrix_linear_eq_zero_of_matrix_lem_10 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 t S = 0 := by
  simp [logPrimeSumDef_10, witt_subspace_eq_zero_of_matrix_lem_4 _ h]

theorem log_prime_prop_lem {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem matrix_linear_le_of_matrix_lem_74 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.logPrimeSumDef_10 (s * t) S ≤ A.logPrimeSumDef_10 s (IsAbsExistsPred156 t S) + A.logPrimeSumDef_10 t S := by
  rw [logPrimeSumDef_10, logPrimeSumDef_10, logPrimeSumDef_10, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (witt_subspace_le_of_matrix_lem_42 ℓ s t S) _

theorem matrix_linear_eq_zero_of_matrix_lem_98 (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = matrixDef_274 ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.ConvexMeasureNs846 κ (IsAbsExistsPred156 t S) a c X y) :
    A.logPrimeSumDef_10 t S = 0 ∧ A.ConvexMeasureNs846 ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : matrixDef_274 ℤ e * t = 1 := by
    ext i j
    simp [ht, matrixDef_274, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : matrixDef_274 ℚ e = matrixMatrixDef_262 ℚ (matrixDef_274 ℤ e) := by
    ext i j
    simp [matrixDef_274]
  have hS : combinatoricsGraphDef_24 e (IsAbsExistsPred156 t S) = S := by
    rw [combinatoricsGraphDef_24, hcast, ← IsAbsExistsPred156, matrix_inj_eq_lem_38, hinv, IsAbsExistsPred156, matrix_inj_exists_lem_8, matrix_eq_lem]
  refine ⟨matrix_linear_eq_zero_of_matrix_lem_10 hinv S, ?_⟩
  have := h.combinatoricsGraphDef_24 e
  rwa [hS] at this

end MatrixLinearNs2830
end PlacedTensorLiouville
