import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs2206
open Matrix Complex MatrixLinearNs2372

variable {g r : ℕ}

def convexMeasureDef_866 {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) : Matrix (Fin (g + r)) (Fin (g + r)) R :=
  reindex finSumFinEquiv finSumFinEquiv A
def IsConvexMeasureLtPred (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)

theorem matrix_linear_eq_of_matrix_lem_196 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h : ∀ x y, A (finSumFinEquiv x) (finSumFinEquiv y) = B (finSumFinEquiv x) (finSumFinEquiv y)) : A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  exact h x y

theorem matrix_linear_eq_of_matrix_lem_1004 {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) (x y : Fin g ⊕ Fin r) :
    convexMeasureDef_866 A (finSumFinEquiv x) (finSumFinEquiv y) = A x y := by simp [convexMeasureDef_866]

theorem matrix_linear_eq_of_matrix_lem_1244 (a : ArtinGaloisNs1088 g) (b : Matrix (Fin g) (Fin r) ℂ) (c : Matrix (Fin r) (Fin g) ℂ) (d : ArtinGaloisNs1088 r) :
    tau_2 (convexMeasureDef_866 (fromBlocks a b c d)) = a ∧ submoduleDef_176 (convexMeasureDef_866 (fromBlocks a b c d)) = b ∧ IsConvexMeasureLtPred (convexMeasureDef_866 (fromBlocks a b c d)) = d :=
  ⟨Matrix.ext fun i j => matrix_linear_eq_of_matrix_lem_1004 _ (.inl i) (.inl j), Matrix.ext fun i j => matrix_linear_eq_of_matrix_lem_1004 _ (.inl i) (.inr j),
    Matrix.ext fun i j => matrix_linear_eq_of_matrix_lem_1004 _ (.inr i) (.inr j)⟩

theorem matrix_abs_lt_lem_26 {T : ArtinGaloisNs1088 (g + r)} (hT : T.IsSymm) : T = convexMeasureDef_866 (fromBlocks (tau_2 T) (submoduleDef_176 T) (submoduleDef_176 T)ᵀ (IsConvexMeasureLtPred T)) :=
  matrix_linear_eq_of_matrix_lem_196 fun x y => by
    rw [matrix_linear_eq_of_matrix_lem_1004]
    rcases x with i | i <;> rcases y with j | j
    exacts [rfl, rfl, hT.apply _ _, rfl]

section
variable {l m n : Type} [Fintype m]
theorem matrix_eq_lem_692 (A : Matrix l m ℝ) (B : Matrix m n ℝ) : matrixMatrixDef_14 (A * B) = matrixMatrixDef_14 A * matrixMatrixDef_14 B := Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_2 (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * matrixMatrixDef_14 B).map re = A.map re * B := by
  ext i j; simp [matrixMatrixDef_14, Matrix.mul_apply, re_sum]
theorem matrix_eq_lem_26 (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * matrixMatrixDef_14 B).map im = A.map im * B := by
  ext i j; simp [matrixMatrixDef_14, Matrix.mul_apply, im_sum]
theorem matrix_eq_lem_472 (A : Matrix m l ℝ) (B : Matrix m n ℂ) : ((matrixMatrixDef_14 A)ᵀ * B).map im = Aᵀ * B.map im := by
  ext i j; simp [matrixMatrixDef_14, Matrix.mul_apply, im_sum]
end

theorem matrix_eq_lem_2318 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℂ) : matrixDef_792 τ * v = v.toRows₁ - τ * v.toRows₂ := by
  conv_lhs => rw [← fromRows_toRows v]
  rw [matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, sub_eq_add_neg]

theorem matrix_linear_eq_lem_1100 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) : (matrixDef_792 τ * matrixMatrixDef_14 v).map re = v.toRows₁ - τ.map re * v.toRows₂ := by
  rw [matrix_eq_lem_2318, ← matrix_eq_lem_2]; ext i j; rfl

theorem matrix_linear_mem_lem_2086 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) : (matrixDef_792 τ * matrixMatrixDef_14 v).map im = -(τ.map im * v.toRows₂) := by
  rw [matrix_eq_lem_2318, ← matrix_eq_lem_26]; ext i j; exact zero_sub _

theorem det_eq_lem_186 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : matrixDef_792 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) = submoduleDef_176 T := by
  have hu : IsUnit ((tau_2 T).map im).det := hT.2.2.det_pos.ne'.isUnit
  have h1 := matrix_linear_eq_lem_1100 (tau_2 T) (polynomial_rings_eq_lem_2610 T)
  have h2 := matrix_linear_mem_lem_2086 (tau_2 T) (polynomial_rings_eq_lem_2610 T)
  conv_rhs at h1 => rw [polynomial_rings_eq_lem_2610, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
  conv_rhs at h2 => rw [polynomial_rings_eq_lem_2610, toRows₂_fromRows, Matrix.mul_neg, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
  exact Matrix.ext fun i j => Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem convex_measure_eq_lem_7214 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (S : ArtinGaloisNs1088 r) : T + IsMatrixCoeffMatrixEqZeroPred g S = IsConvexMeasureExistsPred2 (tau_2 T) (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T + S) := by
  rw [IsConvexMeasureExistsPred2, det_eq_lem_186 hT, matrixLinearDef_1370, add_right_comm, add_sub_cancel_right]
  refine matrix_linear_eq_of_matrix_lem_196 fun x y => ?_
  rw [Matrix.add_apply, show IsMatrixCoeffMatrixEqZeroPred g S = convexMeasureDef_866 _ from rfl, matrix_linear_eq_of_matrix_lem_1004, ← convexMeasureDef_866, matrix_linear_eq_of_matrix_lem_1004]
  rcases x with i | i <;> rcases y with j | j
  exacts [add_zero _, add_zero _, (add_zero _).trans (hT.1.apply _ _), rfl]

theorem matrix_linear_mem_of_matrix_lem_68 (V Z : Matrix (Fin g) (Fin r) ℂ) : ((2 : ℂ)⁻¹ • (Vᵀ * Z + Zᵀ * V)).IsSymm :=
  IsSymm.smul (by rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    add_comm]) _

theorem matrix_linear_mem_lem_1854 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : MatrixLinearNs2262 g r ℝ) {s : ArtinGaloisNs1088 r} (hs : s.IsSymm) :
    IsConvexMeasureExistsPred2 τ v s ∈ absDef_574 g r ∧ tau_2 (IsConvexMeasureExistsPred2 τ v s) = τ ∧ polynomial_rings_eq_lem_2610 (IsConvexMeasureExistsPred2 τ v s) = v ∧ matrixLinearDef_1370 (IsConvexMeasureExistsPred2 τ v s) = s := by
  have h1 : tau_2 (IsConvexMeasureExistsPred2 τ v s) = τ := (matrix_linear_eq_of_matrix_lem_1244 _ _ _ _).1
  have h2 : submoduleDef_176 (IsConvexMeasureExistsPred2 τ v s) = matrixDef_792 τ * matrixMatrixDef_14 v := (matrix_linear_eq_of_matrix_lem_1244 _ _ _ _).2.1
  have h3 : polynomial_rings_eq_lem_2610 (IsConvexMeasureExistsPred2 τ v s) = v := by
    rw [polynomial_rings_eq_lem_2610, h1, h2, matrix_linear_eq_lem_1100, matrix_linear_mem_lem_2086, Matrix.mul_neg, nonsing_inv_mul_cancel_left _ _ hτ.2.det_pos.ne'.isUnit,
      Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel, neg_neg, fromRows_toRows]
  refine ⟨⟨(hτ.1.fromBlocks rfl (hs.sub (matrix_linear_mem_of_matrix_lem_68 _ _))).submatrix _, (congrArg (· ∈ absDef_314 g) h1).mpr hτ⟩, h1, h3, ?_⟩
  rw [matrixLinearDef_1370, h2, h3, ← IsConvexMeasureLtPred, show IsConvexMeasureLtPred (IsConvexMeasureExistsPred2 τ v s) = _ from (matrix_linear_eq_of_matrix_lem_1244 _ _ _ _).2.2, sub_add_cancel]

theorem matrix_linear_iff_lem_676 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : T ∈ absDef_314 (g + r) ↔ ((matrixLinearDef_1370 T).map im).PosDef := by
  have hY : ((tau_2 T).map im).PosDef := hT.2.2
  have e1 : T.map im = (fromBlocks ((tau_2 T).map im) ((submoduleDef_176 T).map im) ((submoduleDef_176 T).map im)ᴴ ((IsConvexMeasureLtPred T).map im)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    conv_lhs => rw [matrix_abs_lt_lem_26 hT.1, convexMeasureDef_866, reindex_apply, ← submatrix_map, fromBlocks_map]
    rfl
  have e2 : (matrixLinearDef_1370 T).map im = (IsConvexMeasureLtPred T).map im - ((submoduleDef_176 T).map im)ᴴ * ((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im := by
    have h1 := matrix_eq_lem_472 (polynomial_rings_eq_lem_2610 T).toRows₂ (submoduleDef_176 T)
    have h2 := matrix_eq_lem_26 (submoduleDef_176 T)ᵀ (polynomial_rings_eq_lem_2610 T).toRows₂
    have h3 : (((tau_2 T).map im)⁻¹)ᵀ = ((tau_2 T).map im)⁻¹ := hY.inv.isHermitian
    conv_rhs at h1 => rw [polynomial_rings_eq_lem_2610, toRows₂_fromRows, transpose_neg, transpose_mul, h3, Matrix.neg_mul]
    conv_rhs at h2 => rw [polynomial_rings_eq_lem_2610, toRows₂_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, transpose_map]
    ext i j
    have h4 := congrFun (congrFun h1 i) j
    have h5 := congrFun (congrFun h2 i) j
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.map_apply, Matrix.neg_apply] at h4 h5
    simp only [matrixLinearDef_1370, IsConvexMeasureLtPred, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_im,
      inv_mul_eq_div, div_ofNat_im, h4, h5]
    ring
  haveI := hY.isUnit.invertible
  have k : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
    fun A => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩, fun h => h.1.posDef_iff_det_ne_zero.2 h.2⟩
  rw [show T ∈ absDef_314 (g + r) ↔ (T.map im).PosDef from and_iff_right hT.1, k, k, e1, e2, posSemidef_submatrix_equiv,
    det_submatrix_equiv_self, hY.fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    mul_ne_zero_iff_left hY.det_pos.ne']

theorem matrix_linear_eq_of_matrix_lem_316 (τ : ArtinGaloisNs1088 g) (Z : Matrix (Fin g) (Fin r) ℂ) (Z' : Matrix (Fin r) (Fin g) ℂ) (W : ArtinGaloisNs1088 r) :
    matrixDef_106 (convexMeasureDef_866 (fromBlocks τ Z Z' W)) = (fromBlocks (matrixDef_106 τ) (fromRows Z 0) (fromRows Z' 0) (fromRows W 1)).submatrix
      (matrix_linear_eq_lem_9940 g r).symm finSumFinEquiv.symm := by
  have e : (1 : ArtinGaloisNs1088 (g + r)) = convexMeasureDef_866 (fromBlocks 1 0 0 1) := by rw [fromBlocks_one, convexMeasureDef_866, reindex_apply, submatrix_one_equiv]
  ext i j
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, matrixDef_106, e]
  rcases x with (i | i) | i | i
  · exact (matrix_linear_eq_of_matrix_lem_1004 _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (matrix_linear_eq_of_matrix_lem_1004 _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (matrix_linear_eq_of_matrix_lem_1004 _ (.inr i) y).trans (by cases y <;> rfl)
  · exact (matrix_linear_eq_of_matrix_lem_1004 _ (.inr i) y).trans (by cases y <;> rfl)

theorem matrixDef_10 {γ : AbelianHeightsNs14 g ℂ} {τ τ' d : ArtinGaloisNs1088 g} (hτ : τ'.IsSymm) (h : γ * matrixDef_106 τ = matrixDef_106 τ' * d) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) :
    combinatorics_graph_eq_lem_20 γ (matrixMatrixDef_14 v) s * matrixDef_106 (convexMeasureDef_866 (r := r) (fromBlocks τ 0 0 0)) =
      matrixDef_106 (IsConvexMeasureExistsPred2 τ' v s) * convexMeasureDef_866 (fromBlocks d (matrixMatrixDef_14 v.toRows₂) 0 1) := by
  rw [IsConvexMeasureExistsPred2, ← convexMeasureDef_866, matrix_linear_eq_of_matrix_lem_316, matrix_linear_eq_of_matrix_lem_316, combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, convexMeasureDef_866, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_multiply, fromBlocks_multiply, show matrixMatrixDef_14 v.toRows₂ = (matrixMatrixDef_14 v).toRows₂ from rfl]
  generalize matrixMatrixDef_14 v = V
  have e1 : (matrixDef_792 τ' * V)ᵀ = -(Vᵀ * J (Fin g) ℂ * matrixDef_106 τ') := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_neg, matrixDef_792, matrixDef_106, J, transpose_fromCols, fromBlocks_mul_fromRows,
      transpose_neg, hτ.eq, fromRows_neg]
    simp
  have e2 : matrixDef_106 τ' * V.toRows₂ + fromRows (matrixDef_792 τ' * V) 0 = V := by
    rw [matrix_eq_lem_2318, matrixDef_106, fromRows_mul, Matrix.one_mul]
    ext (i | i) j <;> simp
  have matrix_linear_eq_lem_9940 : Vᵀ * J (Fin g) ℂ * V = V.toRows₂ᵀ * (matrixDef_792 τ' * V) - (matrixDef_792 τ' * V)ᵀ * V.toRows₂ := by
    have matrix_linear_eq_lem_662 : Vᵀ * J (Fin g) ℂ * (fromRows (matrixDef_792 τ' * V) 0 : MatrixLinearNs2262 g r ℂ) = V.toRows₂ᵀ * (matrixDef_792 τ' * V) := by
      generalize matrixDef_792 τ' * V = Z
      conv_lhs => rw [← fromRows_toRows V]
      rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
      simp
    rw [← matrix_linear_eq_lem_662, e1, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc _ (matrixDef_106 τ'), ← Matrix.mul_add, add_comm, e2]
  congr 2
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, h]
  · rw [fromRows_zero, Matrix.mul_zero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one, e2, Matrix.mul_zero,
      zero_add, zero_add]
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, fromRows_mul, fromRows_mul, Matrix.zero_mul, Matrix.zero_mul,
      e1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc _ γ, h, Matrix.mul_assoc _ (matrixDef_106 τ')]
  · rw [fromRows_zero, Matrix.mul_zero, zero_add, fromBlocks_mul_fromRows, fromRows_mul, matrix_linear_eq_lem_9940]
    ext (i | i) j
    · simp; ring
    · simp

theorem matrix_linear_eq_lem_526 {G : ℕ} (A : AbelianHeightsNs14 G ℂ) (T : ArtinGaloisNs1088 G) :
    A * matrixDef_106 T = fromRows (A.toBlocks₁₁ * T + A.toBlocks₁₂) (A.toBlocks₂₁ * T + A.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [matrixDef_106, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one]

theorem core_arithmetic_eq_lem_24658 {G : ℕ} {α : AbelianHeightsNs14 G ℚ} {T T' k k' : ArtinGaloisNs1088 G} (hk : IsUnit k.det) (hk' : IsUnit k'.det)
    (h : α.map (Rat.cast : ℚ → ℂ) * matrixDef_106 T * k = matrixDef_106 T' * k') : artinGaloisDef_1512 α T = T' := by
  rw [matrix_linear_eq_lem_526, matrixDef_106, fromRows_mul, fromRows_mul, Matrix.one_mul] at h
  obtain ⟨h1, h2⟩ := fromRows_inj h
  rw [← h2, det_mul] at hk'
  rw [← h2, ← Matrix.mul_assoc] at h1
  rw [artinGaloisDef_1512, ((isUnit_iff_isUnit_det k).2 hk).mul_right_cancel h1,
    mul_nonsing_inv_cancel_right _ _ (isUnit_of_mul_isUnit_left hk')]

theorem abs_lt_lem_276 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem matrix_linear_eq_lem_3796 (γ : AbelianHeightsNs14 g ℚ) (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) (f : ℚ →+* ℂ) :
    (combinatorics_graph_eq_lem_20 γ b c).map f = combinatorics_graph_eq_lem_20 (γ.map f) (b.map f) (c.map f) := by
  rw [combinatorics_graph_eq_lem_20, combinatorics_graph_eq_lem_20, ← abs_lt_lem_276 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) ℚ * γ = A
  generalize bᵀ * J (Fin g) ℚ * b = B
  ext i j
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  rcases x with i | i | i <;> rcases y with j | j | j <;> simp [core_arithmetic_eq_lem_17920, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]

theorem polynomial_rings_mem_lem_434 (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) {γ : AbelianHeightsNs14 g ℚ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ) : artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) (IsConvexMeasureExistsPred2 τ v s) =
      IsConvexMeasureExistsPred2 (artinGaloisDef_1512 γ τ) (toR γ * v + submoduleMatrixMatrixDef_2 b) (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * v))) := by
  have hs := (((sqrtNormIntegralDef g).2.2.2 γ hγ).2 τ hτ).1
  have hd : IsUnit ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂).det := by
    by_contra hc
    have h := hs.2.det_pos
    rw [artinGaloisDef_1512, nonsing_inv_apply_not_isUnit _ hc, Matrix.mul_zero, Matrix.map_zero _ zero_im] at h
    rcases isEmpty_or_nonempty (Fin g) with h0 | h0
    · exact hc (by rw [det_isEmpty]; exact isUnit_one)
    · exact h.ne' det_zero
  have h1 : γ.map (Rat.castHom ℂ) * matrixDef_106 τ = matrixDef_106 (artinGaloisDef_1512 γ τ) *
      ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂) := by
    rw [matrix_linear_eq_lem_526, matrixDef_106, fromRows_mul, Matrix.one_mul, artinGaloisDef_1512, nonsing_inv_mul_cancel_right _ _ hd]; rfl
  have h2 : γ.map (Rat.castHom ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    rw [SymplecticGroup.mem_iff, ← abs_lt_lem_276 (Rat.castHom ℂ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      SymplecticGroup.mem_iff.1 hγ]
  have hk : ∀ (d : ArtinGaloisNs1088 g) (u : Matrix (Fin g) (Fin r) ℂ), IsUnit d.det → IsUnit (convexMeasureDef_866 (fromBlocks d u 0 1)).det :=
    fun d u h => by rwa [convexMeasureDef_866, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  have q : ∀ {m n : Type} (A : Matrix m n ℚ), matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 A) = A.map (Rat.castHom ℂ) := fun A => by
    ext i j; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2]
  have witt_subspace_eq_lem_336 : matrixMatrixDef_14 (toR γ * v) = γ.map (Rat.castHom ℂ) * matrixMatrixDef_14 v := by rw [matrix_eq_lem_692, ← q]; rfl
  have core_arithmetic_exists_lem_182 : matrixMatrixDef_14 (matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * v)) = matrixLinearDef_962 (b.map (Rat.castHom ℂ)) (γ.map (Rat.castHom ℂ) * matrixMatrixDef_14 v) := by
    rw [← witt_subspace_eq_lem_336, ← q, matrixLinearDef_962, matrixLinearDef_962, ← abs_lt_lem_276 ofRealHom]
    generalize toR γ * v = w
    refine (Matrix.map_sub _ ofReal_sub _ _).trans ?_
    rw [← matrixMatrixDef_14, ← matrixMatrixDef_14, matrix_eq_lem_692, matrix_eq_lem_692, matrix_eq_lem_692, matrix_eq_lem_692]
    rfl
  refine core_arithmetic_eq_lem_24658 (hk 1 (matrixMatrixDef_14 v.toRows₂) (by simp)) (hk _ (matrixMatrixDef_14 (toR γ * v + submoduleMatrixMatrixDef_2 b).toRows₂) hd) ?_
  rw [Matrix.mul_assoc, ← matrixDef_10 hτ.1 ((Matrix.one_mul _).trans (Matrix.mul_one _).symm), ← matrixDef_10 hs.1 h1,
    ← Matrix.mul_assoc, show (combinatorics_graph_eq_lem_20 γ b c).map (Rat.cast : ℚ → ℂ) = _ from matrix_linear_eq_lem_3796 γ b c (Rat.castHom ℂ),
    (((log_sum_prod_exists_lem g r).1 ℂ).2.2 _ h2 _ _).2.1, Matrix.mul_one, ← core_arithmetic_exists_lem_182, ← witt_subspace_eq_lem_336, ← q b, ← q c]
  congr 2 <;> ext i j <;> simp [matrixMatrixDef_14] <;> ring

theorem det_eq_lem_204 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (γ : IsMultiplicativeSpectrumPoint (g + r)) (h : MatrixLinearNs1276 γ) (T : ArtinGaloisNs1088 (g + r)) :
    (den γ.1 T).det = (den (artin_galois_mem_lem_1100 γ.1) (tau_2 T)).det := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ h
  have k : ∀ x y, ((γ.1 (matrix_linear_eq_lem_9940 g r x) (matrix_linear_eq_lem_9940 g r y) : ℤ) : ℚ) = _ := fun x y => congrFun (congrFun e (matrix_linear_eq_lem_9940 g r x)) (matrix_linear_eq_lem_9940 g r y)
  have h1 : ∀ i j, γ.1 (.inr (Fin.castAdd r i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inl (.inr i)) (.inr (.inl j))).trans (by simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]))
  have h2 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inl j))).trans (by simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]))
  have h3 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inl j))).trans (by simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]))
  have h4 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inr j))).trans (by simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920]))
  have h5 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.natAdd g j)) = if i = j then 1 else 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inr j))).trans (by simp [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, one_apply]))
  have e1 : den γ.1 T = convexMeasureDef_866 (fromBlocks (den (artin_galois_mem_lem_1100 γ.1) (tau_2 T)) (submoduleDef_176 (den γ.1 T)) 0 1) := matrix_linear_eq_of_matrix_lem_196 fun x y => by
    rw [matrix_linear_eq_of_matrix_lem_1004]
    rcases x with i | i <;> rcases y with j | j
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h1, artin_galois_mem_lem_1100, tau_2]
    · rfl
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h4]
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h5, one_apply]
  rw [e1, convexMeasureDef_866, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem cont_eq_lem : ContinuousOn polynomial_rings_eq_lem_2610 (absDef_574 g r) ∧ ContinuousOn matrixLinearDef_1370 (absDef_574 g r) := by
  have t : Continuous fun T : absDef_574 g r => tau_2 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have z : Continuous fun T : absDef_574 g r => submoduleDef_176 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have w : Continuous fun T : absDef_574 g r => IsConvexMeasureLtPred T.1 := continuous_subtype_val.matrix_submatrix _ _
  have y := t.matrix_map continuous_im
  have y' : Continuous fun T : absDef_574 g r => ((tau_2 T.1).map im)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (y.matrix_det.inv₀ fun T => T.2.2.2.det_pos.ne').smul y.matrix_adjugate
  have u := y'.matrix_mul (z.matrix_map continuous_im)
  have v : Continuous fun T : absDef_574 g r => polynomial_rings_eq_lem_2610 T.1 := continuous_matrix fun i j => by
    rcases i with i | i
    · exact ((z.matrix_map continuous_re).matrix_elem i j).sub
        (((t.matrix_map continuous_re).matrix_mul u).matrix_elem i j)
    · exact (u.matrix_elem i j).neg
  have v2 : Continuous fun T : absDef_574 g r => matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T.1).toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v.matrix_elem (.inr i) j)
  have s1 : Continuous fun T : absDef_574 g r => (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T.1).toRows₂)ᵀ * submoduleDef_176 T.1 + (submoduleDef_176 T.1)ᵀ * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T.1).toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  exact ⟨continuousOn_iff_continuous_restrict.2 v,
    continuousOn_iff_continuous_restrict.2 (w.add (s1.const_smul (2 : ℂ)⁻¹))⟩

theorem cont_eq_lem_296 : Continuous fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => IsConvexMeasureExistsPred2 p.1 p.2.1 p.2.2 := by
  have v0 : Continuous fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => p.2.1 := continuous_snd.fst
  have v1 : Continuous fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => (matrixMatrixDef_14 p.2.1).toRows₁ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inl i) j)
  have v2 : Continuous fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => matrixMatrixDef_14 p.2.1.toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inr i) j)
  have z : Continuous fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => matrixDef_792 p.1 * matrixMatrixDef_14 p.2.1 := by
    simp only [matrix_eq_lem_2318]
    exact v1.sub (continuous_fst.matrix_mul v2)
  have s1 : Continuous fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r =>
      (matrixMatrixDef_14 p.2.1.toRows₂)ᵀ * (matrixDef_792 p.1 * matrixMatrixDef_14 p.2.1) + (matrixDef_792 p.1 * matrixMatrixDef_14 p.2.1)ᵀ * matrixMatrixDef_14 p.2.1.toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  have s2 : Continuous fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => p.2.2 - (2 : ℂ)⁻¹ •
      ((matrixMatrixDef_14 p.2.1.toRows₂)ᵀ * (matrixDef_792 p.1 * matrixMatrixDef_14 p.2.1) + (matrixDef_792 p.1 * matrixMatrixDef_14 p.2.1)ᵀ * matrixMatrixDef_14 p.2.1.toRows₂) :=
    continuous_snd.snd.sub (s1.const_smul (2 : ℂ)⁻¹)
  exact (continuous_fst.matrix_fromBlocks z z.matrix_transpose s2).matrix_reindex _ _

theorem matrix_linear_mem_lem_846 (sqrtNormIntegralDef : ArtinGaloisNs94) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) : IsMatrixLinearIffPred138 := by
  intro g r
  have h0 : ∀ T ∈ absDef_574 g r, IsConvexMeasureExistsPred2 (tau_2 T) (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T) = T := fun T hT => by
    have := convex_measure_eq_lem_7214 hT 0
    rw [add_zero, IsMatrixCoeffMatrixEqZeroPred, fromBlocks_zero, reindex_apply, submatrix_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at this
    exact this.symm
  have h1 : ∀ T ∈ absDef_574 g r, (matrixLinearDef_1370 T).IsSymm := fun T hT => (hT.1.submatrix _).add (matrix_linear_mem_of_matrix_lem_68 _ _)
  refine ⟨fun T hT => ⟨h0 T hT, h1 T hT, matrix_linear_iff_lem_676 hT, convex_measure_eq_lem_7214 hT⟩, fun τ hτ v s hs => ?_, det_eq_lem_204 log_sum_prod_exists_lem, cont_eq_lem.1, cont_eq_lem.2,
    cont_eq_lem_296, fun c hc T hT => ?_⟩
  · obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_mem_lem_1854 hτ v hs
    exact ⟨a1, a2, a3, polynomial_rings_le_lem_1128, fun γ hγ b c _ => polynomial_rings_mem_lem_434 sqrtNormIntegralDef log_sum_prod_exists_lem hτ v s hγ b c⟩
  obtain ⟨γ₀, hr⟩ := hc (tau_2 T) hT.2
  obtain ⟨b, hb⟩ : ∃ b : MatrixLinearNs2262 g r ℤ, ∀ i j, |(toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (b.map Int.cast)) i j| ≤ 1 :=
    ⟨Matrix.of fun i j => -round ((toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T) i j), fun i j => by
      simp only [submoduleMatrixMatrixDef_2, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast, Int.cast_neg, Rat.cast_neg,
        ← sub_eq_add_neg]
      exact (abs_sub_round _).trans (by norm_num)⟩
  have hk : ((2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T)).IsSymm :=
    ((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _
  obtain ⟨γ, h, s, e, hx⟩ := (log_sum_prod_exists_lem g r).2.2.2 γ₀ b _ (((h1 T hT).map re).add hk)
  have hs : s.IsSymm := by
    obtain ⟨γ', -, b', s', hs', e'⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 ((log_sum_prod_exists_lem g r).2.2.1 γ h).1
    have k := fun x y => congrFun (congrFun (e.symm.trans e') (matrix_linear_eq_lem_9940 g r x)) (matrix_linear_eq_lem_9940 g r y)
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => by
      simpa [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920] using k (.inl i) (.inr (.inr j))
    rwa [show s = s' from Matrix.ext fun i j => by simpa [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920] using k (.inr (.inl i)) (.inr (.inr j))]
  have matrix_linear_eq_lem_13958 := polynomial_rings_mem_lem_434 sqrtNormIntegralDef log_sum_prod_exists_lem (τ := tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T) ((sqrtNormIntegralDef g).2.1 γ₀).1 (b.map Int.cast) s
  rw [h0 T hT, ← e, ← (sqrtNormIntegralDef _).1, ← (sqrtNormIntegralDef _).1] at matrix_linear_eq_lem_13958
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_mem_lem_1854 hr.1 (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (b.map Int.cast))
    (s := matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T)))
    ((h1 T hT).add (IsSymm.map ((hs.map _).add hk) ofReal))
  refine ⟨γ, h, ?_⟩
  rw [matrix_linear_eq_lem_13958]
  refine ⟨a1, by rwa [a2], by rwa [a3], fun i j => ?_⟩
  rw [polynomial_rings_le_lem_1128]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((hx i j).trans (by norm_num))
  generalize (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (toR (combinatoricsGraphDef_32 γ₀.1) * polynomial_rings_eq_lem_2610 T) = B
  simp only [matrixMatrixDef_14, submoduleMatrixMatrixDef_2, Matrix.add_apply, Matrix.map_apply, add_re, ofReal_re]
  ring

end OptimalSubvarieties.PolynomialRingsNs2206
