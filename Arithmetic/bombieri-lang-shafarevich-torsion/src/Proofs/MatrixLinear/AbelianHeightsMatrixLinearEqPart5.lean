module
public import Proofs.SchemesCurves.AbelianHeightsMatrixExistsPred242

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

private theorem matrix_linear_eq_of_matrix_lem_1222 {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℂ) :
    (-N)⁻¹ = -N⁻¹ := by
  by_cases h : IsUnit N.det
  · exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul N h])
  · have h' : ¬ IsUnit (-N).det := by
      simpa [det_neg, isUnit_iff_ne_zero] using h
    rw [nonsing_inv_apply_not_isUnit N h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

private theorem matrix_linear_eq_of_matrix_lem_1078 {m n : Type*} {M : Matrix m n ℂ}
    (hM : ∀ i j, star (M i j) = M i j) : Mᴴ = Mᵀ := by
  ext i j
  exact hM j i

private theorem matrix_linear_eq_of_matrix_lem_1326 {n : Type*} [Fintype n] (S : Matrix n n ℝ)
    (v : n → ℂ) :
    (star v ⬝ᵥ S.map Complex.ofReal *ᵥ v).re =
      (fun i ↦ (v i).re) ⬝ᵥ S *ᵥ (fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ S *ᵥ (fun i ↦ (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem matrix_linear_eq_zero_of_matrix_lem_18 {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {v : n → ℂ} (core_arithmetic_eq_lem_15176 : star v ⬝ᵥ S.map Complex.ofReal *ᵥ v = 0) : v = 0 := by
  have h := congrArg Complex.re core_arithmetic_eq_lem_15176
  rw [matrix_linear_eq_of_matrix_lem_1326, Complex.zero_re] at h
  have core_arithmetic_eq_of_has_deriv_lem_2 : (fun i ↦ (v i).re) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have hpos := hS.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
    have hnn := hS.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
    rw [star_trivial] at hpos hnn
    linarith
  have core_arithmetic_eq_of_has_deriv_lem : (fun i ↦ (v i).im) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have hpos := hS.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
    have hnn := hS.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
    rw [star_trivial] at hpos hnn
    linarith
  funext i
  exact Complex.ext (congrFun core_arithmetic_eq_of_has_deriv_lem_2 i) (congrFun core_arithmetic_eq_of_has_deriv_lem i)

private theorem det_ne_zero_of_matrix_lem_18 {g : ℕ} {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (hτ : Siegel τ) :
    (matrixMatrixDef_60 δ τ).det ≠ 0 := by
  have hmem : δ.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    have := SymplecticGroup.map_mem hδ (Int.castRingHom ℂ)
    rwa [Int.coe_castRingHom] at this
  rw [← fromBlocks_toBlocks (δ.map (Int.cast : ℤ → ℂ))] at hmem
  obtain ⟨h1, h2, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.1 hmem
  have h_eq_hyp_6764 : ∀ M : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ∃ k : ℤ, M i j = k) → Mᴴ = Mᵀ := by
    intro M hM
    refine matrix_linear_eq_of_matrix_lem_1078 fun i j ↦ ?_
    obtain ⟨k, hk⟩ := hM i j
    rw [hk]
    simp
  set A := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁
  set B := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂
  set C := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁
  set D := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂
  have hA : Aᴴ = Aᵀ := h_eq_hyp_6764 A fun i j ↦ ⟨δ (Sum.inl i) (Sum.inl j), rfl⟩
  have hB : Bᴴ = Bᵀ := h_eq_hyp_6764 B fun i j ↦ ⟨δ (Sum.inl i) (Sum.inr j), rfl⟩
  have hC : Cᴴ = Cᵀ := h_eq_hyp_6764 C fun i j ↦ ⟨δ (Sum.inr i) (Sum.inl j), rfl⟩
  have hD : Dᴴ = Dᵀ := h_eq_hyp_6764 D fun i j ↦ ⟨δ (Sum.inr i) (Sum.inr j), rfl⟩
  have r1 : Cᵀ * A - Aᵀ * C = 0 := sub_eq_zero.2 h1.symm
  have r2 : Cᵀ * B - Aᵀ * D = -1 := by rw [← h3]; abel
  have matrix_linear_le_lem_238 : Dᵀ * A - Bᵀ * C = 1 := by
    have := congrArg transpose h3
    simpa [transpose_sub, transpose_mul] using this
  have matrix_linear_le_lem_1950 : Dᵀ * B - Bᵀ * D = 0 := sub_eq_zero.2 h2.symm
  have key : (C * τ + D)ᴴ * (A * τ + B) - (A * τ + B)ᴴ * (C * τ + D) = τ - τᴴ := by
    simp only [conjTranspose_add, conjTranspose_mul, hA, hB, hC, hD]
    have e : (τᴴ * Cᵀ + Dᵀ) * (A * τ + B) - (τᴴ * Aᵀ + Bᵀ) * (C * τ + D) =
        τᴴ * (Cᵀ * A - Aᵀ * C) * τ + τᴴ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
          (Dᵀ * B - Bᵀ * D) := by
      noncomm_ring
    rw [e, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950]
    noncomm_ring
  have h_step_hyp_29790 : τ - τᴴ = (2 * Complex.I) • (τ.map Complex.im).map Complex.ofReal := by
    ext i j
    have hs : τ j i = τ i j := congrFun (congrFun hτ.1 i) j
    simp only [Matrix.sub_apply, conjTranspose_apply, hs, Matrix.smul_apply, map_apply,
      smul_eq_mul]
    apply Complex.ext
    · simp
    · simp
      ring
  change (C * τ + D).det ≠ 0
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_5208⟩
  apply core_arithmetic_eq_lem_15176
  apply matrix_linear_eq_zero_of_matrix_lem_18 hτ.2
  have h0 : star v ⬝ᵥ ((C * τ + D)ᴴ * (A * τ + B) - (A * τ + B)ᴴ * (C * τ + D)) *ᵥ v = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h_step_hyp_5208, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, h_step_hyp_5208, star_zero, zero_dotProduct]
  rw [key, h_step_hyp_29790, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by simp [Complex.ext_iff])

private theorem matrix_linear_eq_of_matrix_det_lem_98 {g : ℕ}
    (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hY : (matrixMatrixDef_60 δ τ).det ≠ 0) :
    matrixMatrixDef_20 (γ * δ) τ = matrixMatrixDef_20 γ (matrixMatrixDef_20 δ τ) := by
  have mvpoly_poly_coeff_eq_lem_106 : (γ * δ).map (Int.cast : ℤ → ℂ) =
      γ.map (Int.cast : ℤ → ℂ) * δ.map (Int.cast : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have mvpoly_poly_tot_deg_le_lem_206 : γ.map (Int.cast : ℤ → ℂ) * δ.map (Int.cast : ℤ → ℂ) =
      fromBlocks
        ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ +
          (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
        ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ +
          (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂)
        ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ +
          (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
        ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ +
          (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ)),
      ← fromBlocks_toBlocks (δ.map (Int.cast : ℤ → ℂ))]
    rw [fromBlocks_multiply]
  simp only [matrixMatrixDef_20, matrixMatrixDef_60] at hY ⊢
  rw [mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_tot_deg_le_lem_206, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  set A₁ := (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁
  set B₁ := (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂
  set C₁ := (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁
  set D₁ := (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂
  set A₂ := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁
  set B₂ := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂
  set C₂ := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁
  set D₂ := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂
  have h_mem_hyp_1758 : IsUnit (C₂ * τ + D₂).det := isUnit_iff_ne_zero.2 hY
  have e1 : (A₁ * A₂ + B₁ * C₂) * τ + (A₁ * B₂ + B₁ * D₂) =
      A₁ * (A₂ * τ + B₂) + B₁ * (C₂ * τ + D₂) := by noncomm_ring
  have e2 : (C₁ * A₂ + D₁ * C₂) * τ + (C₁ * B₂ + D₁ * D₂) =
      C₁ * (A₂ * τ + B₂) + D₁ * (C₂ * τ + D₂) := by noncomm_ring
  have matrix_linear_eq_lem_9940 : ∀ P Q : Matrix (Fin g) (Fin g) ℂ,
      P * ((A₂ * τ + B₂) * (C₂ * τ + D₂)⁻¹) + Q =
        (P * (A₂ * τ + B₂) + Q * (C₂ * τ + D₂)) * (C₂ * τ + D₂)⁻¹ := by
    intro P Q
    rw [add_mul (P * (A₂ * τ + B₂)), mul_assoc P, mul_assoc Q, mul_nonsing_inv _ h_mem_hyp_1758, mul_one]
  rw [e1, e2, matrix_linear_eq_lem_9940 A₁ B₁, matrix_linear_eq_lem_9940 C₁ D₁, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ h_mem_hyp_1758, mul_assoc,
    ← mul_assoc (C₂ * τ + D₂)⁻¹, nonsing_inv_mul _ h_mem_hyp_1758, one_mul]

private theorem matrix_linear_eq_of_matrix_lem_1344 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : matrixMatrixDef_20 (-γ) τ = matrixMatrixDef_20 γ τ := by
  have hneg : (-γ).map (Int.cast : ℤ → ℂ) = -γ.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp
  simp only [matrixMatrixDef_20, matrixMatrixDef_60, hneg]
  have hb : ∀ M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ,
      (-M).toBlocks₁₁ = -M.toBlocks₁₁ ∧ (-M).toBlocks₁₂ = -M.toBlocks₁₂ ∧
        (-M).toBlocks₂₁ = -M.toBlocks₂₁ ∧ (-M).toBlocks₂₂ = -M.toBlocks₂₂ :=
    fun M ↦ ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := hb (γ.map (Int.cast : ℤ → ℂ))
  rw [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, Matrix.neg_mul, Matrix.neg_mul, ← neg_add, ← neg_add, matrix_linear_eq_of_matrix_lem_1222,
    neg_mul_neg]

theorem matrix_linear_eq_lem_7896 : IsMatrixMemPred := by
  intro g γ δ τ _ hδ hτ
  exact ⟨matrix_linear_eq_of_matrix_det_lem_98 γ δ τ (det_ne_zero_of_matrix_lem_18 hδ hτ),
    matrix_linear_eq_of_matrix_lem_1344 γ τ⟩

end Arithmetic2.AbelianHeights

