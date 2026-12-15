import Proofs.MatrixLinear.ArtinGaloisNs1838DiffDerivEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2724
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.ArtinGaloisNs1838 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {K : Type} [Field K] [CharZero K]

theorem submodule_abs_mem_of_matrix_lem_2 {A : Matrix m n K} : A ∈ submoduleMatrixSubmoduleDef K U ↔ ∀ φ : K →ₗ[ℚ] ℚ, A.map φ ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      intro φ
      convert U.smul_mem (φ 1) hB using 1
      ext i j
      simpa [mul_comm] using φ.map_smul (B i j) 1
    | zero => intro φ; simp
    | add x y _ _ a b => intro φ; rw [Matrix.map_add _ (map_add φ)]; exact U.add_mem (a φ) (b φ)
    | smul t x _ a => exact fun φ => a (φ ∘ₗ LinearMap.mulLeft ℚ t)
  · let b := Basis.ofVectorSpace ℚ K
    have e : A = ∑ k ∈ Finset.univ.biUnion fun p : m × n => (b.repr (A p.1 p.2)).support,
        b k • (A.map (b.coord k)).map Rat.cast := by
      ext i j
      refine (b.linearCombination_repr (A i j)).symm.trans ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (A p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [Rat.smul_def, mul_comm]
    exact e ▸ sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

theorem finrank_eq_lem_54 : finrank K (submoduleMatrixSubmoduleDef K U) = finrank ℚ U := by
  let b := finBasis ℚ U
  have e : submoduleMatrixSubmoduleDef K U = Submodule.span K (Set.range fun i => (b i).1.map (Rat.cast : ℚ → K)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, (b i).2, rfl⟩))
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : _ → ℚ, ∑ i, t i • b i = ⟨A, hA⟩ := ⟨_, b.sum_repr _⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => t i, ?_⟩
    ext i j
    simpa [Matrix.sum_apply] using congrArg (fun x : U => ((x.1 i j : ℚ) : K)) ht
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  refine Fintype.linearIndependent_iff.2 fun t ht k => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
    Fintype.linearIndependent_iff.1 b.linearIndependent (fun k => φ (t k)) (Subtype.ext ?_) k
  ext i j
  have := congrArg φ (congrFun (congrFun ht i) j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (t _), ← Rat.smul_def, map_sum,
    map_smul] at this
  simpa [Matrix.sum_apply, mul_comm] using this

theorem matrix_linear_iff_of_submodule_matrix_lem {x : Matrix m n ℝ} (h : x ∈ submoduleMatrixSubmoduleDef ℝ U) : matrixMatrixDef_14 x ∈ submoduleMatrixSubmoduleDef ℂ U :=
  submodule_abs_mem_of_matrix_lem_2.2 fun φ => submodule_abs_mem_of_matrix_lem_2.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)

theorem matrix_iff_lem_172 {X : Matrix m n ℂ} (h : X ∈ submoduleMatrixSubmoduleDef ℂ U) : X.map re ∈ submoduleMatrixSubmoduleDef ℝ U ∧ X.map im ∈ submoduleMatrixSubmoduleDef ℝ U :=
  ⟨submodule_abs_mem_of_matrix_lem_2.2 fun φ => submodule_abs_mem_of_matrix_lem_2.1 h (φ ∘ₗ reLm.restrictScalars ℚ), submodule_abs_mem_of_matrix_lem_2.2 fun φ => submodule_abs_mem_of_matrix_lem_2.1 h (φ ∘ₗ imLm.restrictScalars ℚ)⟩

theorem convex_measure_eq_of_measurable_lem_130 {x y : Matrix m n ℝ} : I • matrixMatrixDef_14 x - matrixMatrixDef_14 y ∈ submoduleMatrixSubmoduleDef ℂ U ↔ x ∈ submoduleMatrixSubmoduleDef ℝ U ∧ y ∈ submoduleMatrixSubmoduleDef ℝ U := by
  refine ⟨fun h => ⟨?_, neg_mem_iff.1 ?_⟩, fun h => sub_mem (Submodule.smul_mem _ _ (matrix_linear_iff_of_submodule_matrix_lem h.1)) (matrix_linear_iff_of_submodule_matrix_lem h.2)⟩
  · convert (matrix_iff_lem_172 h).2 using 1; ext; simp [matrixMatrixDef_14]
  · convert (matrix_iff_lem_172 h).1 using 1; ext; simp [matrixMatrixDef_14]

theorem submodule_matrix_iff_lem_20 {x : Matrix m n ℝ} : matrixMatrixDef_14 x ∈ submoduleMatrixSubmoduleDef ℂ U ↔ x ∈ submoduleMatrixSubmoduleDef ℝ U := ⟨fun h => (matrix_iff_lem_172 h).1, matrix_linear_iff_of_submodule_matrix_lem⟩

omit [Fintype m] [Fintype n] [CharZero K] in
theorem matrix_linear_mem_of_submodule_matrix_lem_28 {W : Type} [AddCommGroup W] [Module K W] (f : Matrix m n K →ₗ[K] W) {V : Submodule K W}
    (h : ∀ A ∈ U, f (A.map Rat.cast) ∈ V) {x : Matrix m n K} (hx : x ∈ submoduleMatrixSubmoduleDef K U) : f x ∈ V :=
  (Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) : _ ≤ V.comap f) hx
end

theorem matrix_linear_eq_lem_10452 {K K' : Type} [Field K] [Field K'] (f : K →+ K') (c : K) (a : AbelianHeightsNs14 g K) (v : MatrixLinearNs2262 g r K) (S : MatrixLinearNs1734 r K) :
    (linearRecurrenceDef c a v S).map f = linearRecurrenceDef (f c) (a.map f) (v.map f) (S.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective x
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective y
  rw [map_apply, linearRecurrenceDef, linearRecurrenceDef, diff_deriv_eq_lem_2, diff_deriv_eq_lem_2]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;>
    simp [J, mul_apply, one_apply, Fintype.sum_sum_type, apply_ite f]

theorem abs_lt_lem_276 {K K' : Type} [Field K] [Field K'] (f : K →+* K') : (J (Fin g) K).map f = J (Fin g) K' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem matrix_linear_eq_lem_6560 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (v w : MatrixLinearNs2262 g r K) :
    (matrixLinearDef_962 v w).map f = matrixLinearDef_962 (v.map f) (w.map f) := by
  simp only [matrixLinearDef_962, Matrix.map_sub _ (map_sub f), Matrix.map_mul, abs_lt_lem_276, transpose_map]

theorem mvpoly_poly_coeff_lt_lem_20 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {a : AbelianHeightsNs14 g K} (h : PolynomialRingsNs660 a) : PolynomialRingsNs660 (a.map f) := by
  have := congrArg (·.map f) h
  simpa only [PolynomialRingsNs660, Matrix.map_add _ (map_add f), Matrix.map_mul, abs_lt_lem_276, transpose_map, Matrix.map_zero _ (map_zero f)] using this

theorem matrix_linear_eq_lem_3602 {a : AbelianHeightsNs14 g ℝ} (h : PolynomialRingsNs660 a) (v w : MatrixLinearNs2262 g r ℝ) : matrixLinearDef_962 (a * v) w = -matrixLinearDef_962 v (a * w) := by
  have e : aᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * a) := eq_neg_of_add_eq_zero_left h
  simp only [matrixLinearDef_962, transpose_mul, Matrix.mul_assoc _ aᵀ, e, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel

def polyDef_58 (T : ArtinGaloisNs1088 (g + r)) : AbelianHeightsNs14 (g + r) ℂ →ₗ[ℂ] ArtinGaloisNs1088 (g + r) where
  toFun A := matrixDef_792 T * A * matrixDef_106 T
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem matrix_linear_eq_zero_of_det_lem_6 {T : ArtinGaloisNs1088 (g + r)} (hT : (matrixLinearDef_1116 T).det ≠ 0) (A : AbelianHeightsNs14 (g + r) ℂ) :
    polyDef_58 T ⁅matrixLinearDef_1292 T, A⁆ = -(2 * I) • polyDef_58 T A ∧ (polyDef_58 T A = 0 → ⁅matrixLinearDef_1292 T, ⁅matrixLinearDef_1292 T, A⁆⁆ = (2 * I) • ⁅matrixLinearDef_1292 T, A⁆) := by
  have e : matrixLinearDef_1292 T * matrixLinearDef_1116 T = matrixLinearDef_1116 T * fromBlocks (I • 1) 0 0 (-I • 1) := nonsing_inv_mul_cancel_right _ _ hT.isUnit
  have can : ∀ {k : Type} {X Y : Matrix k (artinGaloisDef_1040 (g + r)) ℂ}, X * matrixLinearDef_1116 T = Y * matrixLinearDef_1116 T → X = Y := fun {k X Y} h => by
    rw [← mul_nonsing_inv_cancel_right _ X hT.isUnit, h, mul_nonsing_inv_cancel_right _ _ hT.isUnit]
  obtain ⟨X, hX⟩ : ∃ X, matrixLinearDef_1116 T = fromCols (matrixDef_106 T) X := ⟨_, rfl⟩
  rw [hX] at e can
  simp only [mul_fromCols, fromCols_ext_iff] at can
  rw [mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at e
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at e
  have z : matrixDef_792 T * matrixDef_106 T = 0 := by simp [matrixDef_792, matrixDef_106, fromCols_mul_fromRows]
  have e1 : matrixDef_792 T * matrixLinearDef_1292 T = -I • matrixDef_792 T := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, Matrix.smul_mul, z, smul_zero, and_self])
  generalize matrixLinearDef_1292 T = G at e e1
  refine ⟨?_, fun h => can ?_⟩
  · show matrixDef_792 T * (G * A - A * G) * matrixDef_106 T = -(2 * I) • (matrixDef_792 T * A * matrixDef_106 T)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ G, e.1,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : G * G = -1 := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, smul_smul]; simp)
  have matrix_linear_eq_lem_9940 : G * (A * matrixDef_106 T) = I • (A * matrixDef_106 T) := by
    have h1 : matrixDef_792 T * (A * matrixDef_106 T) = 0 := (Matrix.mul_assoc _ _ _).symm.trans h
    rw [← fromRows_toRows (A * matrixDef_106 T), matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at h1
    have h2 : A * matrixDef_106 T = matrixDef_106 T * (A * matrixDef_106 T).toRows₂ := by
      rw [matrixDef_106.eq_1 T, fromRows_mul, Matrix.one_mul, ← matrixDef_106.eq_1 T, ← h1, fromRows_toRows]
    rw [h2, ← Matrix.mul_assoc, e.1, Matrix.smul_mul]
  have matrix_linear_eq_lem_662 : G * (G * (A * X)) = -(A * X) := by rw [← Matrix.mul_assoc, e2, Matrix.neg_mul, Matrix.one_mul]
  simp only [Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc, e.1, e.2,
    Matrix.mul_smul, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  clear * -
  constructor
  · simp
  · match_scalars
    · linear_combination -I_mul_I
    · ring

end OptimalSubvarieties.MatrixLinearNs2724
