import Proofs.MatrixLinear.MatrixLinearNs368NatDegExists
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs368
open Matrix Complex MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def matrixDef_724 (g r : ℕ) : Matrix (Fin (g + r)) (Fin g) ℂ := (1 : ArtinGaloisNs1088 (g + r)).submatrix (Equiv.refl _) (Fin.castAdd r)
theorem matrix_linear_eq_of_matrix_lem_358 {κ : Type} (A : Matrix κ (Fin (g + r)) ℂ) : A * matrixDef_724 g r = A.submatrix id (Fin.castAdd r) :=
  mul_submatrix_one _ _ _
theorem matrix_linear_eq_lem_12594 (T : ArtinGaloisNs1088 (g + r)) : (matrixDef_724 g r)ᵀ * T * matrixDef_724 g r = T.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
  rw [matrix_linear_eq_of_matrix_lem_358, ← transpose_transpose T, ← transpose_mul, matrix_linear_eq_of_matrix_lem_358]; rfl
theorem matrix_eq_lem_2454 : (matrixDef_724 g r)ᵀ * matrixDef_724 g r = 1 := by
  rw [← Matrix.mul_one (matrixDef_724 g r)ᵀ, matrix_linear_eq_lem_12594, submatrix_one _ (Fin.castAdd_injective _ _)]
theorem matrix_eq_lem_222 : (matrixDef_724 g r).map (starRingEnd ℂ) = matrixDef_724 g r := congrArg (submatrix · _ _) (map_one (sum_iff_lem (n := Fin (g + r))))
theorem convex_measure_eq_of_zmod_lem_38 (T : ArtinGaloisNs1088 (g + r)) (Q : Matrix (artinGaloisDef_1040 (g + r)) (Fin (g + r)) ℂ)
    (h1 : ∀ a i, Q a (Fin.castAdd r i) = star (matrixDef_106 T a (Fin.castAdd r i)))
    (h2 : ∀ a j, Q a (Fin.natAdd g j) = (Pi.single (.inl (Fin.natAdd g j)) 1 : artinGaloisDef_1040 (g + r) → ℂ) a) :
    fromCols (matrixDef_106 T) Q = matrix_linear_exists_lem (matrixDef_724 g r * (matrixDef_724 g r)ᵀ) T := by
  have a : ∀ (A : ArtinGaloisNs1088 (g + r)) i j, (A * (matrixDef_724 g r * (matrixDef_724 g r)ᵀ)) i (Fin.castAdd r j) = A i (Fin.castAdd r j) := fun A i j =>
    congrFun₂ ((matrix_linear_eq_of_matrix_lem_358 (A * (matrixDef_724 g r * (matrixDef_724 g r)ᵀ))).symm.trans (Eq.trans (by rw [Matrix.mul_assoc, Matrix.mul_assoc, matrix_eq_lem_2454, Matrix.mul_one]) (matrix_linear_eq_of_matrix_lem_358 A))) i j
  have b : ∀ (A : ArtinGaloisNs1088 (g + r)) i j, (A * (matrixDef_724 g r * (matrixDef_724 g r)ᵀ)) i (Fin.natAdd g j) = 0 := fun A i j => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (one_apply_ne (i := Fin.natAdd g j) (j := Fin.castAdd r k)
      (Fin.ne_of_val_ne (by simp; omega)))
  have a1 := a 1
  have mvpoly_poly_eq_lem_1986 := b 1
  rw [one_mul] at a1 mvpoly_poly_eq_lem_1986
  ext (i | i) (j | j)
  · rfl
  · induction j using Fin.addCases <;> simp [matrix_linear_exists_lem, h1, h2, a, b, a1, mvpoly_poly_eq_lem_1986, matrixDef_106, Matrix.one_apply, Pi.single_apply]
  · rfl
  · induction j using Fin.addCases <;> simp [matrix_linear_exists_lem, h1, h2, a1, mvpoly_poly_eq_lem_1986, matrixDef_106, Matrix.one_apply]
theorem complex_analytic_prop_lem_94 {F : AbelianHeightsNs14 G ℂ} (h : F.det ≠ 0) : (-I • (F * fromBlocks (I • 1) 0 0 (-I • 1) * F⁻¹)) * F = F * CardStruct := by
  rw [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ h.isUnit, ← mul_smul_comm, fromBlocks_smul]
  simp [smul_smul]

abbrev coeff_deg_sum_mem_lem : AbelianHeightsNs14 G ℚ →+* AbelianHeightsNs14 G ℂ := (Rat.castHom ℂ).mapMatrix
abbrev coreArithmeticDef_62 (𝔨 : Lie G) : Submodule ℂ (AbelianHeightsNs14 G ℂ) := Submodule.span ℂ (coeff_deg_sum_mem_lem '' (𝔨 : Set (AbelianHeightsNs14 G ℚ)))
theorem core_arithmetic_eq_of_coprime_lem_4 {𝔨 : Lie G} {A : AbelianHeightsNs14 G ℂ} (h : ∀ B ∈ 𝔨, A * coeff_deg_sum_mem_lem B - coeff_deg_sum_mem_lem B * A ∈ coreArithmeticDef_62 𝔨) : ∀ B ∈ coreArithmeticDef_62 𝔨, A * B - B * A ∈ coreArithmeticDef_62 𝔨 :=
  (Submodule.span_le (p := (coreArithmeticDef_62 𝔨).comap (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A))).2 (Set.image_subset_iff.2 h)
theorem tac_step_4 {𝔨 : Lie G} {A : AbelianHeightsNs14 G ℂ} (h : ∀ B ∈ 𝔨, A * coeff_deg_sum_mem_lem B - coeff_deg_sum_mem_lem B * A ∈ coreArithmeticDef_62 𝔨) : ArtinGaloisNs636 (-I • A) (coreArithmeticDef_62 𝔨) := by
  refine ⟨fun A a => core_arithmetic_eq_of_coprime_lem_4 fun B b => neg_sub (coeff_deg_sum_mem_lem B * A) _ ▸ neg_mem (core_arithmetic_eq_of_coprime_lem_4 (fun C c => Submodule.subset_span
    ⟨_, 𝔨.lie_mem b c, by rw [Ring.lie_def, map_sub, map_mul, map_mul]⟩) A a), fun A a => ?_, fun B b => ?_⟩
  · induction a using Submodule.span_induction with
    | mem x h => obtain ⟨B, b, rfl⟩ := h; exact Submodule.subset_span ⟨B, b, by ext; simp⟩
    | zero => simp
    | add x y _ _ a b => exact (map_add sum_iff_lem x y).symm ▸ add_mem a b
    | smul c x _ a => exact (show sum_iff_lem (c • x) = starRingEnd ℂ c • sum_iff_lem x by ext; simp) ▸ Submodule.smul_mem _ _ a
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (core_arithmetic_eq_of_coprime_lem_4 h B b)
theorem deriv_sum_prod_eq_lem_4 (𝔨 : Lie G) (T : ArtinGaloisNs1088 G) :
    Submodule.span ℂ ((fun A => matrixDef_792 T * coeff_deg_sum_mem_lem A * matrixDef_106 T) '' (𝔨 : Set (AbelianHeightsNs14 G ℚ))) = (coreArithmeticDef_62 𝔨).map (ev T) := by
  rw [Submodule.map_span, Set.image_image]; rfl
theorem matrix_linear_eq_lem_11170 {𝔨 : Lie G} (h : ∀ A ∈ 𝔨, PolynomialRingsNs660 A) {T : ArtinGaloisNs1088 G} (s : T.IsSymm) : ∀ Z ∈ (coreArithmeticDef_62 𝔨).map (ev T), Z.IsSymm := by
  rw [← deriv_sum_prod_eq_lem_4]
  refine (Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap .id)).2
    (Set.image_subset_iff.2 fun A a => ?_)
  have e : matrixDef_792 T = (matrixDef_106 T)ᵀ * J (Fin G) ℂ := by simp [matrixDef_792, matrixDef_106, J, transpose_fromRows, fromCols_mul_fromBlocks, s.eq]
  have := congrArg coeff_deg_sum_mem_lem (h A a)
  rw [map_add, map_mul, map_mul, map_zero, show coeff_deg_sum_mem_lem (J _ ℚ) = J _ ℂ by simp [J, fromBlocks_map, Matrix.map_neg],
    add_eq_zero_iff_neg_eq] at this
  change (matrixDef_792 T * coeff_deg_sum_mem_lem A * matrixDef_106 T)ᵀ = matrixDef_792 T * coeff_deg_sum_mem_lem A * matrixDef_106 T
  rw [e, Matrix.mul_assoc _ (J _ ℂ), transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg,
    Matrix.mul_assoc]
  exact congrArg (_ * ·) (congrArg (· * matrixDef_106 T) this)

end OptimalSubvarieties.MatrixLinearNs368
