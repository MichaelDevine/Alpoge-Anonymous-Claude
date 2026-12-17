import Proofs.Matrix.MatrixDetSubmoduleEq49

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_10200
open Matrix Complex aux_sym_9078 aux_sym_2832.aux_sym_6390 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {K : Type} [Field K] [CharZero K]

theorem linear_map_iff_of_matrix_lem {A : Matrix m n K} : A ∈ aux_sym_9204 K U ↔ ∀ φ : K →ₗ[ℚ] ℚ, A.map φ ∈ U := by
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

theorem finrank_eq_lem_17 : finrank K (aux_sym_9204 K U) = finrank ℚ U := by
  let b := finBasis ℚ U
  have e : aux_sym_9204 K U = Submodule.span K (Set.range fun i => (b i).1.map (Rat.cast : ℚ → K)) := by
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

theorem complex_of_matrix_lem_11 {x : Matrix m n ℝ} (h : x ∈ aux_sym_9204 ℝ U) : aux_sym_267 x ∈ aux_sym_9204 ℂ U :=
  linear_map_iff_of_matrix_lem.2 fun φ => linear_map_iff_of_matrix_lem.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)

theorem aux_lem_30934 {X : Matrix m n ℂ} (h : X ∈ aux_sym_9204 ℂ U) : X.map re ∈ aux_sym_9204 ℝ U ∧ X.map im ∈ aux_sym_9204 ℝ U :=
  ⟨linear_map_iff_of_matrix_lem.2 fun φ => linear_map_iff_of_matrix_lem.1 h (φ ∘ₗ reLm.restrictScalars ℚ), linear_map_iff_of_matrix_lem.2 fun φ => linear_map_iff_of_matrix_lem.1 h (φ ∘ₗ imLm.restrictScalars ℚ)⟩

theorem aux_lem_25085 {x y : Matrix m n ℝ} : I • aux_sym_267 x - aux_sym_267 y ∈ aux_sym_9204 ℂ U ↔ x ∈ aux_sym_9204 ℝ U ∧ y ∈ aux_sym_9204 ℝ U := by
  refine ⟨fun h => ⟨?_, neg_mem_iff.1 ?_⟩, fun h => sub_mem (Submodule.smul_mem _ _ (complex_of_matrix_lem_11 h.1)) (complex_of_matrix_lem_11 h.2)⟩
  · convert (aux_lem_30934 h).2 using 1; ext; simp [aux_sym_267]
  · convert (aux_lem_30934 h).1 using 1; ext; simp [aux_sym_267]

theorem aux_iff_lem_953 {x : Matrix m n ℝ} : aux_sym_267 x ∈ aux_sym_9204 ℂ U ↔ x ∈ aux_sym_9204 ℝ U := ⟨fun h => (aux_lem_30934 h).1, complex_of_matrix_lem_11⟩

omit [Fintype m] [Fintype n] [CharZero K] in
theorem mem_of_matrix_submodule_lem_15 {W : Type} [AddCommGroup W] [Module K W] (f : Matrix m n K →ₗ[K] W) {V : Submodule K W}
    (h : ∀ A ∈ U, f (A.map Rat.cast) ∈ V) {x : Matrix m n K} (hx : x ∈ aux_sym_9204 K U) : f x ∈ V :=
  (Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) : _ ≤ V.comap f) hx
end

theorem aux_eq_lem_12282 {K K' : Type} [Field K] [Field K'] (f : K →+ K') (c : K) (a : AuxNs196 g K) (v : aux_sym_8656 g r K) (S : AuxNs4330 r K) :
    (aux_sym_241 c a v S).map f = aux_sym_241 (f c) (a.map f) (v.map f) (S.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective x
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective y
  rw [map_apply, aux_sym_241, aux_sym_241, aux_eq_lem_305, aux_eq_lem_305]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;>
    simp [J, mul_apply, one_apply, Fintype.sum_sum_type, apply_ite f]

theorem aux_sym_6333 {K K' : Type} [Field K] [Field K'] (f : K →+* K') : (J (Fin g) K).map f = J (Fin g) K' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem aux_eq_lem_7659 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (v w : aux_sym_8656 g r K) :
    (aux_sym_6869 v w).map f = aux_sym_6869 (v.map f) (w.map f) := by
  simp only [aux_sym_6869, Matrix.map_sub _ (map_sub f), Matrix.map_mul, aux_sym_6333, transpose_map]

theorem aux_lem_22712 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {a : AuxNs196 g K} (h : aux_sym_2941 a) : aux_sym_2941 (a.map f) := by
  have := congrArg (·.map f) h
  simpa only [aux_sym_2941, Matrix.map_add _ (map_add f), Matrix.map_mul, aux_sym_6333, transpose_map, Matrix.map_zero _ (map_zero f)] using this

theorem aux_eq_lem_4350 {a : AuxNs196 g ℝ} (h : aux_sym_2941 a) (v w : aux_sym_8656 g r ℝ) : aux_sym_6869 (a * v) w = -aux_sym_6869 v (a * w) := by
  have e : aᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * a) := eq_neg_of_add_eq_zero_left h
  simp only [aux_sym_6869, transpose_mul, Matrix.mul_assoc _ aᵀ, e, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel

def aux_sym_4258 (T : aux_sym_3628 (g + r)) : AuxNs196 (g + r) ℂ →ₗ[ℂ] aux_sym_3628 (g + r) where
  toFun A := aux_sym_9036 T * A * aux_sym_1179 T
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem aux_lem_4982 {T : aux_sym_3628 (g + r)} (hT : (aux_sym_7649 T).det ≠ 0) (A : AuxNs196 (g + r) ℂ) :
    aux_sym_4258 T ⁅aux_sym_8744 T, A⁆ = -(2 * I) • aux_sym_4258 T A ∧ (aux_sym_4258 T A = 0 → ⁅aux_sym_8744 T, ⁅aux_sym_8744 T, A⁆⁆ = (2 * I) • ⁅aux_sym_8744 T, A⁆) := by
  have e : aux_sym_8744 T * aux_sym_7649 T = aux_sym_7649 T * fromBlocks (I • 1) 0 0 (-I • 1) := nonsing_inv_mul_cancel_right _ _ hT.isUnit
  have can : ∀ {k : Type} {X Y : Matrix k (aux_sym_6975 (g + r)) ℂ}, X * aux_sym_7649 T = Y * aux_sym_7649 T → X = Y := fun {k X Y} h => by
    rw [← mul_nonsing_inv_cancel_right _ X hT.isUnit, h, mul_nonsing_inv_cancel_right _ _ hT.isUnit]
  obtain ⟨X, hX⟩ : ∃ X, aux_sym_7649 T = fromCols (aux_sym_1179 T) X := ⟨_, rfl⟩
  rw [hX] at e can
  simp only [mul_fromCols, fromCols_ext_iff] at can
  rw [mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at e
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at e
  have z : aux_sym_9036 T * aux_sym_1179 T = 0 := by simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]
  have e1 : aux_sym_9036 T * aux_sym_8744 T = -I • aux_sym_9036 T := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, Matrix.smul_mul, z, smul_zero, and_self])
  generalize aux_sym_8744 T = G at e e1
  refine ⟨?_, fun h => can ?_⟩
  · show aux_sym_9036 T * (G * A - A * G) * aux_sym_1179 T = -(2 * I) • (aux_sym_9036 T * A * aux_sym_1179 T)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ G, e.1,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : G * G = -1 := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, smul_smul]; simp)
  have aux_sym_7858 : G * (A * aux_sym_1179 T) = I • (A * aux_sym_1179 T) := by
    have h1 : aux_sym_9036 T * (A * aux_sym_1179 T) = 0 := (Matrix.mul_assoc _ _ _).symm.trans h
    rw [← fromRows_toRows (A * aux_sym_1179 T), aux_sym_9036, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at h1
    have h2 : A * aux_sym_1179 T = aux_sym_1179 T * (A * aux_sym_1179 T).toRows₂ := by
      rw [aux_sym_1179.eq_1 T, fromRows_mul, Matrix.one_mul, ← aux_sym_1179.eq_1 T, ← h1, fromRows_toRows]
    rw [h2, ← Matrix.mul_assoc, e.1, Matrix.smul_mul]
  have aux_sym_755 : G * (G * (A * X)) = -(A * X) := by rw [← Matrix.mul_assoc, e2, Matrix.neg_mul, Matrix.one_mul]
  simp only [Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc, e.1, e.2,
    Matrix.mul_smul, aux_sym_7858, aux_sym_755]
  clear * -
  constructor
  · simp
  · match_scalars
    · linear_combination -I_mul_I
    · ring

end aux_sym_2832.aux_sym_10200
