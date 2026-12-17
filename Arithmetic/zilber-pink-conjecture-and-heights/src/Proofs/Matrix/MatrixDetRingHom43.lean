import Proofs.Convex.ConvexMatrixDet2

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_10416
open Matrix Complex aux_sym_9078

variable {g r : ℕ}

def aux_sym_10513 {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) : Matrix (Fin (g + r)) (Fin (g + r)) R :=
  reindex finSumFinEquiv finSumFinEquiv A
def aux_sym_237 (T : aux_sym_3628 (g + r)) : aux_sym_3628 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)

theorem eq_of_matrix_lem_136 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h : ∀ x y, A (finSumFinEquiv x) (finSumFinEquiv y) = B (finSumFinEquiv x) (finSumFinEquiv y)) : A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  exact h x y

theorem eq_of_matrix_lem_660 {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) (x y : Fin g ⊕ Fin r) :
    aux_sym_10513 A (finSumFinEquiv x) (finSumFinEquiv y) = A x y := by simp [aux_sym_10513]

theorem eq_of_matrix_complex_lem_261 (a : aux_sym_3628 g) (b : Matrix (Fin g) (Fin r) ℂ) (c : Matrix (Fin r) (Fin g) ℂ) (d : aux_sym_3628 r) :
    aux_sym_358 (aux_sym_10513 (fromBlocks a b c d)) = a ∧ aux_sym_5578 (aux_sym_10513 (fromBlocks a b c d)) = b ∧ aux_sym_237 (aux_sym_10513 (fromBlocks a b c d)) = d :=
  ⟨Matrix.ext fun i j => eq_of_matrix_lem_660 _ (.inl i) (.inl j), Matrix.ext fun i j => eq_of_matrix_lem_660 _ (.inl i) (.inr j),
    Matrix.ext fun i j => eq_of_matrix_lem_660 _ (.inr i) (.inr j)⟩

theorem aux_eq_lem_5059 {T : aux_sym_3628 (g + r)} (hT : T.IsSymm) : T = aux_sym_10513 (fromBlocks (aux_sym_358 T) (aux_sym_5578 T) (aux_sym_5578 T)ᵀ (aux_sym_237 T)) :=
  eq_of_matrix_lem_136 fun x y => by
    rw [eq_of_matrix_lem_660]
    rcases x with i | i <;> rcases y with j | j
    exacts [rfl, rfl, hT.apply _ _, rfl]

section
variable {l m n : Type} [Fintype m]
theorem aux_lem_7235 (A : Matrix l m ℝ) (B : Matrix m n ℝ) : aux_sym_267 (A * B) = aux_sym_267 A * aux_sym_267 B := Matrix.map_mul (f := ofRealHom)
theorem eq_of_matrix_complex_lem_2 (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * aux_sym_267 B).map re = A.map re * B := by
  ext i j; simp [aux_sym_267, Matrix.mul_apply, re_sum]
theorem eq_of_matrix_complex_lem_4 (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * aux_sym_267 B).map im = A.map im * B := by
  ext i j; simp [aux_sym_267, Matrix.mul_apply, im_sum]
theorem eq_of_matrix_complex_lem_42 (A : Matrix m l ℝ) (B : Matrix m n ℂ) : ((aux_sym_267 A)ᵀ * B).map im = Aᵀ * B.map im := by
  ext i j; simp [aux_sym_267, Matrix.mul_apply, im_sum]
end

theorem eq_of_complex_lem_846 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℂ) : aux_sym_9036 τ * v = v.toRows₁ - τ * v.toRows₂ := by
  conv_lhs => rw [← fromRows_toRows v]
  rw [aux_sym_9036, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, sub_eq_add_neg]

theorem aux_eq_lem_1377 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) : (aux_sym_9036 τ * aux_sym_267 v).map re = v.toRows₁ - τ.map re * v.toRows₂ := by
  rw [eq_of_complex_lem_846, ← eq_of_matrix_complex_lem_2]; ext i j; rfl

theorem aux_eq_lem_12296 (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) : (aux_sym_9036 τ * aux_sym_267 v).map im = -(τ.map im * v.toRows₂) := by
  rw [eq_of_complex_lem_846, ← eq_of_matrix_complex_lem_4]; ext i j; exact zero_sub _

theorem aux_eq_lem_8377 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : aux_sym_9036 (aux_sym_358 T) * aux_sym_267 (aux_sym_4028 T) = aux_sym_5578 T := by
  have hu : IsUnit ((aux_sym_358 T).map im).det := hT.2.2.det_pos.ne'.isUnit
  have h1 := aux_eq_lem_1377 (aux_sym_358 T) (aux_sym_4028 T)
  have h2 := aux_eq_lem_12296 (aux_sym_358 T) (aux_sym_4028 T)
  conv_rhs at h1 => rw [aux_sym_4028, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
  conv_rhs at h2 => rw [aux_sym_4028, toRows₂_fromRows, Matrix.mul_neg, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
  exact Matrix.ext fun i j => Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem aux_eq_lem_15556 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (S : aux_sym_3628 r) : T + aux_sym_161 g S = aux_sym_283 (aux_sym_358 T) (aux_sym_4028 T) (aux_sym_9323 T + S) := by
  rw [aux_sym_283, aux_eq_lem_8377 hT, aux_sym_9323, add_right_comm, add_sub_cancel_right]
  refine eq_of_matrix_lem_136 fun x y => ?_
  rw [Matrix.add_apply, show aux_sym_161 g S = aux_sym_10513 _ from rfl, eq_of_matrix_lem_660, ← aux_sym_10513, eq_of_matrix_lem_660]
  rcases x with i | i <;> rcases y with j | j
  exacts [add_zero _, add_zero _, (add_zero _).trans (hT.1.apply _ _), rfl]

theorem complex_of_matrix_lem_65 (V Z : Matrix (Fin g) (Fin r) ℂ) : ((2 : ℂ)⁻¹ • (Vᵀ * Z + Zᵀ * V)).IsSymm :=
  IsSymm.smul (by rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    add_comm]) _

theorem aux_eq_lem_10981 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_8656 g r ℝ) {s : aux_sym_3628 r} (hs : s.IsSymm) :
    aux_sym_283 τ v s ∈ aux_sym_10858 g r ∧ aux_sym_358 (aux_sym_283 τ v s) = τ ∧ aux_sym_4028 (aux_sym_283 τ v s) = v ∧ aux_sym_9323 (aux_sym_283 τ v s) = s := by
  have h1 : aux_sym_358 (aux_sym_283 τ v s) = τ := (eq_of_matrix_complex_lem_261 _ _ _ _).1
  have h2 : aux_sym_5578 (aux_sym_283 τ v s) = aux_sym_9036 τ * aux_sym_267 v := (eq_of_matrix_complex_lem_261 _ _ _ _).2.1
  have h3 : aux_sym_4028 (aux_sym_283 τ v s) = v := by
    rw [aux_sym_4028, h1, h2, aux_eq_lem_1377, aux_eq_lem_12296, Matrix.mul_neg, nonsing_inv_mul_cancel_left _ _ hτ.2.det_pos.ne'.isUnit,
      Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel, neg_neg, fromRows_toRows]
  refine ⟨⟨(hτ.1.fromBlocks rfl (hs.sub (complex_of_matrix_lem_65 _ _))).submatrix _, (congrArg (· ∈ aux_sym_5808 g) h1).mpr hτ⟩, h1, h3, ?_⟩
  rw [aux_sym_9323, h2, h3, ← aux_sym_237, show aux_sym_237 (aux_sym_283 τ v s) = _ from (eq_of_matrix_complex_lem_261 _ _ _ _).2.2, sub_add_cancel]

theorem aux_iff_lem_1128 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : T ∈ aux_sym_5808 (g + r) ↔ ((aux_sym_9323 T).map im).PosDef := by
  have hY : ((aux_sym_358 T).map im).PosDef := hT.2.2
  have e1 : T.map im = (fromBlocks ((aux_sym_358 T).map im) ((aux_sym_5578 T).map im) ((aux_sym_5578 T).map im)ᴴ ((aux_sym_237 T).map im)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    conv_lhs => rw [aux_eq_lem_5059 hT.1, aux_sym_10513, reindex_apply, ← submatrix_map, fromBlocks_map]
    rfl
  have e2 : (aux_sym_9323 T).map im = (aux_sym_237 T).map im - ((aux_sym_5578 T).map im)ᴴ * ((aux_sym_358 T).map im)⁻¹ * (aux_sym_5578 T).map im := by
    have h1 := eq_of_matrix_complex_lem_42 (aux_sym_4028 T).toRows₂ (aux_sym_5578 T)
    have h2 := eq_of_matrix_complex_lem_4 (aux_sym_5578 T)ᵀ (aux_sym_4028 T).toRows₂
    have h3 : (((aux_sym_358 T).map im)⁻¹)ᵀ = ((aux_sym_358 T).map im)⁻¹ := hY.inv.isHermitian
    conv_rhs at h1 => rw [aux_sym_4028, toRows₂_fromRows, transpose_neg, transpose_mul, h3, Matrix.neg_mul]
    conv_rhs at h2 => rw [aux_sym_4028, toRows₂_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, transpose_map]
    ext i j
    have h4 := congrFun (congrFun h1 i) j
    have h5 := congrFun (congrFun h2 i) j
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.map_apply, Matrix.neg_apply] at h4 h5
    simp only [aux_sym_9323, aux_sym_237, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_im,
      inv_mul_eq_div, div_ofNat_im, h4, h5]
    ring
  haveI := hY.isUnit.invertible
  have k : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
    fun A => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩, fun h => h.1.posDef_iff_det_ne_zero.2 h.2⟩
  rw [show T ∈ aux_sym_5808 (g + r) ↔ (T.map im).PosDef from and_iff_right hT.1, k, k, e1, e2, posSemidef_submatrix_equiv,
    det_submatrix_equiv_self, hY.fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    mul_ne_zero_iff_left hY.det_pos.ne']

theorem eq_of_matrix_complex_lem_59 (τ : aux_sym_3628 g) (Z : Matrix (Fin g) (Fin r) ℂ) (Z' : Matrix (Fin r) (Fin g) ℂ) (W : aux_sym_3628 r) :
    aux_sym_1179 (aux_sym_10513 (fromBlocks τ Z Z' W)) = (fromBlocks (aux_sym_1179 τ) (fromRows Z 0) (fromRows Z' 0) (fromRows W 1)).submatrix
      (aux_sym_7858 g r).symm finSumFinEquiv.symm := by
  have e : (1 : aux_sym_3628 (g + r)) = aux_sym_10513 (fromBlocks 1 0 0 1) := by rw [fromBlocks_one, aux_sym_10513, reindex_apply, submatrix_one_equiv]
  ext i j
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, aux_sym_1179, e]
  rcases x with (i | i) | i | i
  · exact (eq_of_matrix_lem_660 _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (eq_of_matrix_lem_660 _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (eq_of_matrix_lem_660 _ (.inr i) y).trans (by cases y <;> rfl)
  · exact (eq_of_matrix_lem_660 _ (.inr i) y).trans (by cases y <;> rfl)

theorem aux_sym_288 {γ : AuxNs196 g ℂ} {τ τ' d : aux_sym_3628 g} (hτ : τ'.IsSymm) (h : γ * aux_sym_1179 τ = aux_sym_1179 τ' * d) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) :
    aux_sym_175 γ (aux_sym_267 v) s * aux_sym_1179 (aux_sym_10513 (r := r) (fromBlocks τ 0 0 0)) =
      aux_sym_1179 (aux_sym_283 τ' v s) * aux_sym_10513 (fromBlocks d (aux_sym_267 v.toRows₂) 0 1) := by
  rw [aux_sym_283, ← aux_sym_10513, eq_of_matrix_complex_lem_59, eq_of_matrix_complex_lem_59, aux_sym_175, aux_sym_7739, aux_sym_10513, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_multiply, fromBlocks_multiply, show aux_sym_267 v.toRows₂ = (aux_sym_267 v).toRows₂ from rfl]
  generalize aux_sym_267 v = V
  have e1 : (aux_sym_9036 τ' * V)ᵀ = -(Vᵀ * J (Fin g) ℂ * aux_sym_1179 τ') := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_neg, aux_sym_9036, aux_sym_1179, J, transpose_fromCols, fromBlocks_mul_fromRows,
      transpose_neg, hτ.eq, fromRows_neg]
    simp
  have e2 : aux_sym_1179 τ' * V.toRows₂ + fromRows (aux_sym_9036 τ' * V) 0 = V := by
    rw [eq_of_complex_lem_846, aux_sym_1179, fromRows_mul, Matrix.one_mul]
    ext (i | i) j <;> simp
  have aux_sym_7858 : Vᵀ * J (Fin g) ℂ * V = V.toRows₂ᵀ * (aux_sym_9036 τ' * V) - (aux_sym_9036 τ' * V)ᵀ * V.toRows₂ := by
    have aux_sym_755 : Vᵀ * J (Fin g) ℂ * (fromRows (aux_sym_9036 τ' * V) 0 : aux_sym_8656 g r ℂ) = V.toRows₂ᵀ * (aux_sym_9036 τ' * V) := by
      generalize aux_sym_9036 τ' * V = Z
      conv_lhs => rw [← fromRows_toRows V]
      rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
      simp
    rw [← aux_sym_755, e1, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc _ (aux_sym_1179 τ'), ← Matrix.mul_add, add_comm, e2]
  congr 2
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, h]
  · rw [fromRows_zero, Matrix.mul_zero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one, e2, Matrix.mul_zero,
      zero_add, zero_add]
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, fromRows_mul, fromRows_mul, Matrix.zero_mul, Matrix.zero_mul,
      e1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc _ γ, h, Matrix.mul_assoc _ (aux_sym_1179 τ')]
  · rw [fromRows_zero, Matrix.mul_zero, zero_add, fromBlocks_mul_fromRows, fromRows_mul, aux_sym_7858]
    ext (i | i) j
    · simp; ring
    · simp

theorem eq_of_complex_lem_37 {G : ℕ} (A : AuxNs196 G ℂ) (T : aux_sym_3628 G) :
    A * aux_sym_1179 T = fromRows (A.toBlocks₁₁ * T + A.toBlocks₁₂) (A.toBlocks₂₁ * T + A.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [aux_sym_1179, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one]

theorem aux_sym_10528 {G : ℕ} {α : AuxNs196 G ℚ} {T T' k k' : aux_sym_3628 G} (hk : IsUnit k.det) (hk' : IsUnit k'.det)
    (h : α.map (Rat.cast : ℚ → ℂ) * aux_sym_1179 T * k = aux_sym_1179 T' * k') : complexDef_601 α T = T' := by
  rw [eq_of_complex_lem_37, aux_sym_1179, fromRows_mul, fromRows_mul, Matrix.one_mul] at h
  obtain ⟨h1, h2⟩ := fromRows_inj h
  rw [← h2, det_mul] at hk'
  rw [← h2, ← Matrix.mul_assoc] at h1
  rw [complexDef_601, ((isUnit_iff_isUnit_det k).2 hk).mul_right_cancel h1,
    mul_nonsing_inv_cancel_right _ _ (isUnit_of_mul_isUnit_left hk')]

theorem aux_sym_6333 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem eq_of_ring_hom_lem_132 (γ : AuxNs196 g ℚ) (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) (f : ℚ →+* ℂ) :
    (aux_sym_175 γ b c).map f = aux_sym_175 (γ.map f) (b.map f) (c.map f) := by
  rw [aux_sym_175, aux_sym_175, ← aux_sym_6333 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) ℚ * γ = A
  generalize bᵀ * J (Fin g) ℚ * b = B
  ext i j
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective j
  rcases x with i | i | i <;> rcases y with j | j | j <;> simp [aux_sym_7739, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]

theorem aux_lem_22877 (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_8656 g r ℝ) (s : aux_sym_3628 r) {γ : AuxNs196 g ℚ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) : complexDef_601 (aux_sym_175 γ b c) (aux_sym_283 τ v s) =
      aux_sym_283 (complexDef_601 γ τ) (toR γ * v + aux_sym_4062 b) (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * v))) := by
  have hs := (((aux_sym_1247 g).2.2.2 γ hγ).2 τ hτ).1
  have hd : IsUnit ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂).det := by
    by_contra hc
    have h := hs.2.det_pos
    rw [complexDef_601, nonsing_inv_apply_not_isUnit _ hc, Matrix.mul_zero, Matrix.map_zero _ zero_im] at h
    rcases isEmpty_or_nonempty (Fin g) with h0 | h0
    · exact hc (by rw [det_isEmpty]; exact isUnit_one)
    · exact h.ne' det_zero
  have h1 : γ.map (Rat.castHom ℂ) * aux_sym_1179 τ = aux_sym_1179 (complexDef_601 γ τ) *
      ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂) := by
    rw [eq_of_complex_lem_37, aux_sym_1179, fromRows_mul, Matrix.one_mul, complexDef_601, nonsing_inv_mul_cancel_right _ _ hd]; rfl
  have h2 : γ.map (Rat.castHom ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    rw [SymplecticGroup.mem_iff, ← aux_sym_6333 (Rat.castHom ℂ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      SymplecticGroup.mem_iff.1 hγ]
  have hk : ∀ (d : aux_sym_3628 g) (u : Matrix (Fin g) (Fin r) ℂ), IsUnit d.det → IsUnit (aux_sym_10513 (fromBlocks d u 0 1)).det :=
    fun d u h => by rwa [aux_sym_10513, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  have q : ∀ {m n : Type} (A : Matrix m n ℚ), aux_sym_267 (aux_sym_4062 A) = A.map (Rat.castHom ℂ) := fun A => by
    ext i j; simp [aux_sym_267, aux_sym_4062]
  have aux_sym_1323 : aux_sym_267 (toR γ * v) = γ.map (Rat.castHom ℂ) * aux_sym_267 v := by rw [aux_lem_7235, ← q]; rfl
  have aux_sym_1492 : aux_sym_267 (aux_sym_6869 (aux_sym_4062 b) (toR γ * v)) = aux_sym_6869 (b.map (Rat.castHom ℂ)) (γ.map (Rat.castHom ℂ) * aux_sym_267 v) := by
    rw [← aux_sym_1323, ← q, aux_sym_6869, aux_sym_6869, ← aux_sym_6333 ofRealHom]
    generalize toR γ * v = w
    refine (Matrix.map_sub _ ofReal_sub _ _).trans ?_
    rw [← aux_sym_267, ← aux_sym_267, aux_lem_7235, aux_lem_7235, aux_lem_7235, aux_lem_7235]
    rfl
  refine aux_sym_10528 (hk 1 (aux_sym_267 v.toRows₂) (by simp)) (hk _ (aux_sym_267 (toR γ * v + aux_sym_4062 b).toRows₂) hd) ?_
  rw [Matrix.mul_assoc, ← aux_sym_288 hτ.1 ((Matrix.one_mul _).trans (Matrix.mul_one _).symm), ← aux_sym_288 hs.1 h1,
    ← Matrix.mul_assoc, show (aux_sym_175 γ b c).map (Rat.cast : ℚ → ℂ) = _ from eq_of_ring_hom_lem_132 γ b c (Rat.castHom ℂ),
    (((aux_sym_1112 g r).1 ℂ).2.2 _ h2 _ _).2.1, Matrix.mul_one, ← aux_sym_1492, ← aux_sym_1323, ← q b, ← q c]
  congr 2 <;> ext i j <;> simp [aux_sym_267] <;> ring

theorem det_eq_lem_38 (aux_sym_1112 : auxDef_12460) (γ : aux_sym_5458 (g + r)) (h : AuxNs3229 γ) (T : aux_sym_3628 (g + r)) :
    (den γ.1 T).det = (den (aux_sym_8626 γ.1) (aux_sym_358 T)).det := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (aux_sym_1112 g r).2.2.1 γ h
  have k : ∀ x y, ((γ.1 (aux_sym_7858 g r x) (aux_sym_7858 g r y) : ℤ) : ℚ) = _ := fun x y => congrFun (congrFun e (aux_sym_7858 g r x)) (aux_sym_7858 g r y)
  have h1 : ∀ i j, γ.1 (.inr (Fin.castAdd r i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inl (.inr i)) (.inr (.inl j))).trans (by simp [aux_sym_175, aux_sym_7739]))
  have h2 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inl j))).trans (by simp [aux_sym_175, aux_sym_7739]))
  have h3 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inl j))).trans (by simp [aux_sym_175, aux_sym_7739]))
  have h4 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inr j))).trans (by simp [aux_sym_175, aux_sym_7739]))
  have h5 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.natAdd g j)) = if i = j then 1 else 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inr j))).trans (by simp [aux_sym_175, aux_sym_7739, one_apply]))
  have e1 : den γ.1 T = aux_sym_10513 (fromBlocks (den (aux_sym_8626 γ.1) (aux_sym_358 T)) (aux_sym_5578 (den γ.1 T)) 0 1) := eq_of_matrix_lem_136 fun x y => by
    rw [eq_of_matrix_lem_660]
    rcases x with i | i <;> rcases y with j | j
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h1, aux_sym_8626, aux_sym_358]
    · rfl
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h4]
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h5, one_apply]
  rw [e1, aux_sym_10513, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem aux_decl_22 : ContinuousOn aux_sym_4028 (aux_sym_10858 g r) ∧ ContinuousOn aux_sym_9323 (aux_sym_10858 g r) := by
  have t : Continuous fun T : aux_sym_10858 g r => aux_sym_358 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have z : Continuous fun T : aux_sym_10858 g r => aux_sym_5578 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have w : Continuous fun T : aux_sym_10858 g r => aux_sym_237 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have y := t.matrix_map continuous_im
  have y' : Continuous fun T : aux_sym_10858 g r => ((aux_sym_358 T.1).map im)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (y.matrix_det.inv₀ fun T => T.2.2.2.det_pos.ne').smul y.matrix_adjugate
  have u := y'.matrix_mul (z.matrix_map continuous_im)
  have v : Continuous fun T : aux_sym_10858 g r => aux_sym_4028 T.1 := continuous_matrix fun i j => by
    rcases i with i | i
    · exact ((z.matrix_map continuous_re).matrix_elem i j).sub
        (((t.matrix_map continuous_re).matrix_mul u).matrix_elem i j)
    · exact (u.matrix_elem i j).neg
  have v2 : Continuous fun T : aux_sym_10858 g r => aux_sym_267 (aux_sym_4028 T.1).toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v.matrix_elem (.inr i) j)
  have s1 : Continuous fun T : aux_sym_10858 g r => (aux_sym_267 (aux_sym_4028 T.1).toRows₂)ᵀ * aux_sym_5578 T.1 + (aux_sym_5578 T.1)ᵀ * aux_sym_267 (aux_sym_4028 T.1).toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  exact ⟨continuousOn_iff_continuous_restrict.2 v,
    continuousOn_iff_continuous_restrict.2 (w.add (s1.const_smul (2 : ℂ)⁻¹))⟩

theorem continuous_lem_178 : Continuous fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => aux_sym_283 p.1 p.2.1 p.2.2 := by
  have v0 : Continuous fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => p.2.1 := continuous_snd.fst
  have v1 : Continuous fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => (aux_sym_267 p.2.1).toRows₁ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inl i) j)
  have v2 : Continuous fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => aux_sym_267 p.2.1.toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inr i) j)
  have z : Continuous fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => aux_sym_9036 p.1 * aux_sym_267 p.2.1 := by
    simp only [eq_of_complex_lem_846]
    exact v1.sub (continuous_fst.matrix_mul v2)
  have s1 : Continuous fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r =>
      (aux_sym_267 p.2.1.toRows₂)ᵀ * (aux_sym_9036 p.1 * aux_sym_267 p.2.1) + (aux_sym_9036 p.1 * aux_sym_267 p.2.1)ᵀ * aux_sym_267 p.2.1.toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  have s2 : Continuous fun p : aux_sym_3628 g × aux_sym_8656 g r ℝ × aux_sym_3628 r => p.2.2 - (2 : ℂ)⁻¹ •
      ((aux_sym_267 p.2.1.toRows₂)ᵀ * (aux_sym_9036 p.1 * aux_sym_267 p.2.1) + (aux_sym_9036 p.1 * aux_sym_267 p.2.1)ᵀ * aux_sym_267 p.2.1.toRows₂) :=
    continuous_snd.snd.sub (s1.const_smul (2 : ℂ)⁻¹)
  exact (continuous_fst.matrix_fromBlocks z z.matrix_transpose s2).matrix_reindex _ _

theorem aux_lem_10100 (aux_sym_1247 : AuxNs459) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) : auxDef_13014 := by
  intro g r
  have h0 : ∀ T ∈ aux_sym_10858 g r, aux_sym_283 (aux_sym_358 T) (aux_sym_4028 T) (aux_sym_9323 T) = T := fun T hT => by
    have := aux_eq_lem_15556 hT 0
    rw [add_zero, aux_sym_161, fromBlocks_zero, reindex_apply, submatrix_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at this
    exact this.symm
  have h1 : ∀ T ∈ aux_sym_10858 g r, (aux_sym_9323 T).IsSymm := fun T hT => (hT.1.submatrix _).add (complex_of_matrix_lem_65 _ _)
  refine ⟨fun T hT => ⟨h0 T hT, h1 T hT, aux_iff_lem_1128 hT, aux_eq_lem_15556 hT⟩, fun τ hτ v s hs => ?_, det_eq_lem_38 aux_sym_1112, aux_decl_22.1, aux_decl_22.2,
    continuous_lem_178, fun c hc T hT => ?_⟩
  · obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_eq_lem_10981 hτ v hs
    exact ⟨a1, a2, a3, aux_sym_6438, fun γ hγ b c _ => aux_lem_22877 aux_sym_1247 aux_sym_1112 hτ v s hγ b c⟩
  obtain ⟨γ₀, hr⟩ := hc (aux_sym_358 T) hT.2
  obtain ⟨b, hb⟩ : ∃ b : aux_sym_8656 g r ℤ, ∀ i j, |(toR (aux_sym_345 γ₀.1) * aux_sym_4028 T + aux_sym_4062 (b.map Int.cast)) i j| ≤ 1 :=
    ⟨Matrix.of fun i j => -round ((toR (aux_sym_345 γ₀.1) * aux_sym_4028 T) i j), fun i j => by
      simp only [aux_sym_4062, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast, Int.cast_neg, Rat.cast_neg,
        ← sub_eq_add_neg]
      exact (abs_sub_round _).trans (by norm_num)⟩
  have hk : ((2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T)).IsSymm :=
    ((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _
  obtain ⟨γ, h, s, e, hx⟩ := (aux_sym_1112 g r).2.2.2 γ₀ b _ (((h1 T hT).map re).add hk)
  have hs : s.IsSymm := by
    obtain ⟨γ', -, b', s', hs', e'⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 ((aux_sym_1112 g r).2.2.1 γ h).1
    have k := fun x y => congrFun (congrFun (e.symm.trans e') (aux_sym_7858 g r x)) (aux_sym_7858 g r y)
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => by
      simpa [aux_sym_175, aux_sym_7739] using k (.inl i) (.inr (.inr j))
    rwa [show s = s' from Matrix.ext fun i j => by simpa [aux_sym_175, aux_sym_7739] using k (.inr (.inl i)) (.inr (.inr j))]
  have aux_sym_10896 := aux_lem_22877 aux_sym_1247 aux_sym_1112 (τ := aux_sym_358 T) hT.2 (aux_sym_4028 T) (aux_sym_9323 T) ((aux_sym_1247 g).2.1 γ₀).1 (b.map Int.cast) s
  rw [h0 T hT, ← e, ← (aux_sym_1247 _).1, ← (aux_sym_1247 _).1] at aux_sym_10896
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_eq_lem_10981 hr.1 (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T + aux_sym_4062 (b.map Int.cast))
    (s := aux_sym_9323 T + aux_sym_267 (aux_sym_4062 s + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T)))
    ((h1 T hT).add (IsSymm.map ((hs.map _).add hk) ofReal))
  refine ⟨γ, h, ?_⟩
  rw [aux_sym_10896]
  refine ⟨a1, by rwa [a2], by rwa [a3], fun i j => ?_⟩
  rw [aux_sym_6438]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((hx i j).trans (by norm_num))
  generalize (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T) = B
  simp only [aux_sym_267, aux_sym_4062, Matrix.add_apply, Matrix.map_apply, add_re, ofReal_re]
  ring

end aux_sym_2832.aux_sym_10416
