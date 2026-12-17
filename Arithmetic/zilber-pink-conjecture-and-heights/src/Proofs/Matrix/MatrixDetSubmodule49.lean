import Proofs.Convex.ConvexMatrixDetExists
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.AuxNs1054
open Matrix Complex aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def aux_sym_8258 (g r : ℕ) : Matrix (Fin (g + r)) (Fin g) ℂ := (1 : aux_sym_3628 (g + r)).submatrix (Equiv.refl _) (Fin.castAdd r)
theorem eq_of_matrix_complex_lem_72 {κ : Type} (A : Matrix κ (Fin (g + r)) ℂ) : A * aux_sym_8258 g r = A.submatrix id (Fin.castAdd r) :=
  mul_submatrix_one _ _ _
theorem aux_eq_lem_14866 (T : aux_sym_3628 (g + r)) : (aux_sym_8258 g r)ᵀ * T * aux_sym_8258 g r = T.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
  rw [eq_of_matrix_complex_lem_72, ← transpose_transpose T, ← transpose_mul, eq_of_matrix_complex_lem_72]; rfl
theorem aux_eq_lem_13485 : (aux_sym_8258 g r)ᵀ * aux_sym_8258 g r = 1 := by
  rw [← Matrix.mul_one (aux_sym_8258 g r)ᵀ, aux_eq_lem_14866, submatrix_one _ (Fin.castAdd_injective _ _)]
theorem complex_eq_lem_51 : (aux_sym_8258 g r).map (starRingEnd ℂ) = aux_sym_8258 g r := congrArg (submatrix · _ _) (map_one (aux_decl_411 (n := Fin (g + r))))
theorem aux_lem_2735 (T : aux_sym_3628 (g + r)) (Q : Matrix (aux_sym_6975 (g + r)) (Fin (g + r)) ℂ)
    (h1 : ∀ a i, Q a (Fin.castAdd r i) = star (aux_sym_1179 T a (Fin.castAdd r i)))
    (h2 : ∀ a j, Q a (Fin.natAdd g j) = (Pi.single (.inl (Fin.natAdd g j)) 1 : aux_sym_6975 (g + r) → ℂ) a) :
    fromCols (aux_sym_1179 T) Q = aux_sym_53 (aux_sym_8258 g r * (aux_sym_8258 g r)ᵀ) T := by
  have a : ∀ (A : aux_sym_3628 (g + r)) i j, (A * (aux_sym_8258 g r * (aux_sym_8258 g r)ᵀ)) i (Fin.castAdd r j) = A i (Fin.castAdd r j) := fun A i j =>
    congrFun₂ ((eq_of_matrix_complex_lem_72 (A * (aux_sym_8258 g r * (aux_sym_8258 g r)ᵀ))).symm.trans (Eq.trans (by rw [Matrix.mul_assoc, Matrix.mul_assoc, aux_eq_lem_13485, Matrix.mul_one]) (eq_of_matrix_complex_lem_72 A))) i j
  have b : ∀ (A : aux_sym_3628 (g + r)) i j, (A * (aux_sym_8258 g r * (aux_sym_8258 g r)ᵀ)) i (Fin.natAdd g j) = 0 := fun A i j => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (one_apply_ne (i := Fin.natAdd g j) (j := Fin.castAdd r k)
      (Fin.ne_of_val_ne (by simp; omega)))
  have a1 := a 1
  have aux_sym_8407 := b 1
  rw [one_mul] at a1 aux_sym_8407
  ext (i | i) (j | j)
  · rfl
  · induction j using Fin.addCases <;> simp [aux_sym_53, h1, h2, a, b, a1, aux_sym_8407, aux_sym_1179, Matrix.one_apply, Pi.single_apply]
  · rfl
  · induction j using Fin.addCases <;> simp [aux_sym_53, h1, h2, a1, aux_sym_8407, aux_sym_1179, Matrix.one_apply]
theorem aux_lem_26548 {F : AuxNs196 G ℂ} (h : F.det ≠ 0) : (-I • (F * fromBlocks (I • 1) 0 0 (-I • 1) * F⁻¹)) * F = F * auxDef_6 := by
  rw [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ h.isUnit, ← mul_smul_comm, fromBlocks_smul]
  simp [smul_smul]

abbrev aux_decl_38 : AuxNs196 G ℚ →+* AuxNs196 G ℂ := (Rat.castHom ℂ).mapMatrix
abbrev aux_sym_251 (𝔨 : Lie G) : Submodule ℂ (AuxNs196 G ℂ) := Submodule.span ℂ (aux_decl_38 '' (𝔨 : Set (AuxNs196 G ℚ)))
theorem aux_lem_4952 {𝔨 : Lie G} {A : AuxNs196 G ℂ} (h : ∀ B ∈ 𝔨, A * aux_decl_38 B - aux_decl_38 B * A ∈ aux_sym_251 𝔨) : ∀ B ∈ aux_sym_251 𝔨, A * B - B * A ∈ aux_sym_251 𝔨 :=
  (Submodule.span_le (p := (aux_sym_251 𝔨).comap (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A))).2 (Set.image_subset_iff.2 h)
theorem aux_sym_1573 {𝔨 : Lie G} {A : AuxNs196 G ℂ} (h : ∀ B ∈ 𝔨, A * aux_decl_38 B - aux_decl_38 B * A ∈ aux_sym_251 𝔨) : AuxStruct77 (-I • A) (aux_sym_251 𝔨) := by
  refine ⟨fun A a => aux_lem_4952 fun B b => neg_sub (aux_decl_38 B * A) _ ▸ neg_mem (aux_lem_4952 (fun C c => Submodule.subset_span
    ⟨_, 𝔨.lie_mem b c, by rw [Ring.lie_def, map_sub, map_mul, map_mul]⟩) A a), fun A a => ?_, fun B b => ?_⟩
  · induction a using Submodule.span_induction with
    | mem x h => obtain ⟨B, b, rfl⟩ := h; exact Submodule.subset_span ⟨B, b, by ext; simp⟩
    | zero => simp
    | add x y _ _ a b => exact (map_add aux_decl_411 x y).symm ▸ add_mem a b
    | smul c x _ a => exact (show aux_decl_411 (c • x) = starRingEnd ℂ c • aux_decl_411 x by ext; simp) ▸ Submodule.smul_mem _ _ a
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (aux_lem_4952 h B b)
theorem aux_eq_lem_16546 (𝔨 : Lie G) (T : aux_sym_3628 G) :
    Submodule.span ℂ ((fun A => aux_sym_9036 T * aux_decl_38 A * aux_sym_1179 T) '' (𝔨 : Set (AuxNs196 G ℚ))) = (aux_sym_251 𝔨).map (ev T) := by
  rw [Submodule.map_span, Set.image_image]; rfl
theorem aux_lem_26420 {𝔨 : Lie G} (h : ∀ A ∈ 𝔨, aux_sym_2941 A) {T : aux_sym_3628 G} (s : T.IsSymm) : ∀ Z ∈ (aux_sym_251 𝔨).map (ev T), Z.IsSymm := by
  rw [← aux_eq_lem_16546]
  refine (Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap .id)).2
    (Set.image_subset_iff.2 fun A a => ?_)
  have e : aux_sym_9036 T = (aux_sym_1179 T)ᵀ * J (Fin G) ℂ := by simp [aux_sym_9036, aux_sym_1179, J, transpose_fromRows, fromCols_mul_fromBlocks, s.eq]
  have := congrArg aux_decl_38 (h A a)
  rw [map_add, map_mul, map_mul, map_zero, show aux_decl_38 (J _ ℚ) = J _ ℂ by simp [J, fromBlocks_map, Matrix.map_neg],
    add_eq_zero_iff_neg_eq] at this
  change (aux_sym_9036 T * aux_decl_38 A * aux_sym_1179 T)ᵀ = aux_sym_9036 T * aux_decl_38 A * aux_sym_1179 T
  rw [e, Matrix.mul_assoc _ (J _ ℂ), transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg,
    Matrix.mul_assoc]
  exact congrArg (_ * ·) (congrArg (· * aux_sym_1179 T) this)

end aux_sym_2832.AuxNs1054
