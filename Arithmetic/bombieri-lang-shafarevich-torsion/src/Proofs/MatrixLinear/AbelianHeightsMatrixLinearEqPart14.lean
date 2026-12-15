module
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

open scoped ComplexOrder

variable {g : ℕ}

private theorem matrix_linear_eq_of_matrix_lem_212 {A B C D σ τ : Matrix (Fin g) (Fin g) ℂ}
    (h₁ : Cᵀ * A - Aᵀ * C = 0) (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1)
    (h₄ : Dᵀ * B - Bᵀ * D = 0) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have e : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) =
      σ * (Cᵀ * A - Aᵀ * C) * τ + σ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
        (Dᵀ * B - Bᵀ * D) := by
    noncomm_ring
  rw [e, h₁, h₂, h₃, h₄]
  noncomm_ring

private theorem matrix_linear_eq_zero_of_matrix_lem_60 {Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ}
    (h : Γᵀ * J (Fin g) ℂ * Γ = J (Fin g) ℂ) :
    Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₁ - Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₁ = 0 ∧
      Γ.toBlocks₂₁ᵀ * Γ.toBlocks₁₂ - Γ.toBlocks₁₁ᵀ * Γ.toBlocks₂₂ = -1 ∧
      Γ.toBlocks₂₂ᵀ * Γ.toBlocks₁₁ - Γ.toBlocks₁₂ᵀ * Γ.toBlocks₂₁ = 1 ∧
      Γ.toBlocks₂₂ᵀ * Γ.toBlocks₁₂ - Γ.toBlocks₁₂ᵀ * Γ.toBlocks₂₂ = 0 := by
  rw [← fromBlocks_toBlocks Γ, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := fromBlocks_inj.mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h₁]; noncomm_ring
  · rw [← h₂]; noncomm_ring
  · rw [← h₃]; noncomm_ring
  · rw [← h₄]; noncomm_ring

private theorem matrix_linear_eq_of_matrix_lem_1290 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.map (Int.cast : ℤ → ℂ))ᵀ * J (Fin g) ℂ * γ.map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  have h : (γᵀ * J (Fin g) ℤ * γ).map (Int.castRingHom ℂ) = (J (Fin g) ℤ).map (Int.castRingHom ℂ) :=
    by rw [SymplecticGroup.mem_iff'.mp hγ]
  rw [Matrix.map_mul, Matrix.map_mul, map_J, transpose_map] at h
  simpa only [Int.coe_castRingHom] using h

private theorem matrix_linear_eq_of_matrix_lem_18 {m n : Type*} (M : Matrix m n ℤ) :
    (M.map (Int.cast : ℤ → ℂ))ᴴ = (M.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem matrix_linear_eq_of_matrix_lem_844 {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ.IsSymm) :
    σ - σᴴ = (2 * I) • (σ.map Complex.im).map (Complex.ofReal) := by
  ext i j
  rw [Matrix.sub_apply, conjTranspose_apply, hσ.apply i j, Matrix.smul_apply, map_apply, map_apply,
    smul_eq_mul, Complex.star_def, Complex.sub_conj]
  push_cast
  ring

private theorem matrix_linear_iff_of_matrix_lem_6 {Y : Matrix (Fin g) (Fin g) ℝ} :
    (Y.map Complex.ofReal).PosDef ↔ Y.PosDef := by
  have h_eq_hyp_2950 : ∀ u v : Fin g → ℝ, (fun i => (u i : ℂ)) ⬝ᵥ (Y.map Complex.ofReal *ᵥ
      fun i => (v i : ℂ)) = ((u ⬝ᵥ (Y *ᵥ v) : ℝ) : ℂ) := by
    intro u v
    simp [dotProduct, mulVec]
  have h_eq_hyp_2502 : ∀ u : Fin g → ℝ, star (fun i => (u i : ℂ)) = fun i => (u i : ℂ) := by
    intro u
    ext i
    simp
  have h_matrix_eq_hyp_24 : (Y.map Complex.ofReal).IsHermitian ↔ Y.IsHermitian := by
    unfold IsHermitian
    constructor <;> intro h <;> ext i j <;> have := congrFun (congrFun h i) j <;>
      simp_all [conjTranspose_apply]
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (h_matrix_eq_hyp_24.mp h.1) fun x hx => ?_
    have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 =>
      hx (funext fun i => by simpa using congrFun h0 i)
    have := h.dotProduct_mulVec_pos hx'
    rw [h_eq_hyp_2502, h_eq_hyp_2950] at this
    simpa using Complex.zero_lt_real.mp this
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (h_matrix_eq_hyp_24.mpr h.1) fun w hw => ?_
    set a : Fin g → ℝ := fun i => (w i).re with ha
    set b : Fin g → ℝ := fun i => (w i).im with hb
    have hw' : w = (fun i => (a i : ℂ)) + I • fun i => (b i : ℂ) := by
      ext i
      simp only [ha, hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm]
      exact (Complex.re_add_im _).symm
    have h_eq_hyp_4784 : Yᵀ = Y := by
      have := h.1
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hsym : a ⬝ᵥ (Y *ᵥ b) = b ⬝ᵥ (Y *ᵥ a) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h_eq_hyp_4784]
    have key : star w ⬝ᵥ (Y.map Complex.ofReal *ᵥ w) =
        ((a ⬝ᵥ (Y *ᵥ a) + b ⬝ᵥ (Y *ᵥ b) : ℝ) : ℂ) := by
      rw [hw', star_add, star_smul, h_eq_hyp_2502, h_eq_hyp_2502, mulVec_add, mulVec_smul, dotProduct_add,
        add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, h_eq_hyp_2950, h_eq_hyp_2950, h_eq_hyp_2950, h_eq_hyp_2950, hsym]
      simp only [smul_eq_mul, Complex.star_def, conj_I]
      rw [Complex.ofReal_add]
      linear_combination (-((b ⬝ᵥ (Y *ᵥ b) : ℝ) : ℂ)) * I_sq
    rw [key, Complex.zero_lt_real]
    have hnn : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ (Y *ᵥ u) := fun u => by
      simpa using h.posSemidef.dotProduct_mulVec_nonneg u
    have hpos : ∀ u : Fin g → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (Y *ᵥ u) := fun u hu => by
      simpa using h.dotProduct_mulVec_pos hu
    by_cases ha0 : a = 0
    · have polynomial_rings_eq_lem_496 : b ≠ 0 := by
        rintro polynomial_rings_eq_lem_496
        apply hw
        rw [hw', ha0, polynomial_rings_eq_lem_496]
        ext i
        simp
      exact add_pos_of_nonneg_of_pos (hnn a) (hpos b polynomial_rings_eq_lem_496)
    · exact add_pos_of_pos_of_nonneg (hpos a ha0) (hnn b)

private theorem det_prop_of_matrix_lem {A B C D τ : Matrix (Fin g) (Fin g) ℂ}
    (h₁ : Cᵀ * A - Aᵀ * C = 0) (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1)
    (h₄ : Dᵀ * B - Bᵀ * D = 0) (hA : Aᴴ = Aᵀ) (hB : Bᴴ = Bᵀ) (hC : Cᴴ = Cᵀ) (hD : Dᴴ = Dᵀ)
    (hτ : Siegel τ) :
    IsUnit (C * τ + D).det ∧ Siegel ((A * τ + B) * (C * τ + D)⁻¹) := by
  set P := C * τ + D with h_step_hyp_50862
  set N := A * τ + B with h_step_hyp_57466
  have h_exists_hyp_348 : ((τ.map Complex.im).map Complex.ofReal).PosDef := matrix_linear_iff_of_matrix_lem_6.mpr hτ.2
  have hH : Pᴴ * N - Nᴴ * P = (2 * I) • (τ.map Complex.im).map Complex.ofReal := by
    rw [← matrix_linear_eq_of_matrix_lem_844 hτ.1, h_step_hyp_50862, h_step_hyp_57466, conjTranspose_add, conjTranspose_add,
      conjTranspose_mul, conjTranspose_mul, hA, hB, hC, hD]
    exact matrix_linear_eq_of_matrix_lem_212 h₁ h₂ h₃ h₄
  have hT : Pᵀ * N - Nᵀ * P = 0 := by
    rw [h_step_hyp_50862, h_step_hyp_57466, transpose_add, transpose_add, transpose_mul, transpose_mul,
      matrix_linear_eq_of_matrix_lem_212 h₁ h₂ h₃ h₄, hτ.1.eq, sub_self]
  have diff_det_eq_of_matrix_lem_6 : IsUnit P.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_25710⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have e := congrArg (fun M => star v ⬝ᵥ (M *ᵥ v)) hH
    simp only [sub_mulVec, ← mulVec_mulVec, h_step_hyp_25710, mulVec_zero, dotProduct_mulVec, ← star_mulVec,
      star_zero, zero_vecMul, zero_dotProduct, sub_zero, smul_mulVec, dotProduct_smul,
      smul_eq_mul] at e
    have hpos := h_exists_hyp_348.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176
    rw [dotProduct_mulVec] at hpos
    have : (2 * I) * (star v ᵥ* (τ.map Complex.im).map Complex.ofReal ⬝ᵥ v) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hpos.ne'
    exact this e.symm
  have h_val_hyp_196 : IsUnit P := (isUnit_iff_isUnit_det P).mpr diff_det_eq_of_matrix_lem_6
  clear_value P N
  obtain ⟨σ, h_step_hyp_62168⟩ : ∃ σ, σ = N * P⁻¹ := ⟨_, rfl⟩
  rw [← h_step_hyp_62168]
  have hN : N = σ * P := by rw [h_step_hyp_62168, Matrix.mul_assoc, nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, Matrix.mul_one]
  have hsymm : σ.IsSymm := by
    have h_step_hyp_45370 : IsUnit Pᵀ := (isUnit_iff_isUnit_det _).mpr (by rwa [det_transpose])
    rw [hN, transpose_mul] at hT
    have e : Pᵀ * ((σᵀ - σ) * P) = Pᵀ * (0 * P) := by
      calc Pᵀ * ((σᵀ - σ) * P) = -(Pᵀ * (σ * P) - Pᵀ * σᵀ * P) := by noncomm_ring
        _ = Pᵀ * (0 * P) := by rw [hT]; simp
    have e2 := h_val_hyp_196.mul_right_cancel (h_step_hyp_45370.mul_left_cancel e)
    exact sub_eq_zero.mp e2
  refine ⟨diff_det_eq_of_matrix_lem_6, hsymm, ?_⟩
  rw [← matrix_linear_iff_of_matrix_lem_6]
  have e : star P * (σ.map Complex.im).map Complex.ofReal * P =
      (τ.map Complex.im).map Complex.ofReal := by
    have e1 : (2 * I) • (Pᴴ * (σ.map Complex.im).map Complex.ofReal * P) =
        (2 * I) • (τ.map Complex.im).map Complex.ofReal := by
      calc (2 * I) • (Pᴴ * (σ.map Complex.im).map Complex.ofReal * P)
          = Pᴴ * ((2 * I) • (σ.map Complex.im).map Complex.ofReal) * P := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Pᴴ * N - Nᴴ * P := by
            rw [← matrix_linear_eq_of_matrix_lem_844 hsymm, hN, conjTranspose_mul]
            noncomm_ring
        _ = _ := hH
    rw [star_eq_conjTranspose]
    exact smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) e1
  exact (IsUnit.posDef_star_left_conjugate_iff h_val_hyp_196).mp (e ▸ h_exists_hyp_348)

private theorem matrix_linear_eq_of_matrix_lem_320 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
      γ'.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) +
        γ'.toBlocks₁₂.map (Int.cast : ℤ → ℂ) * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem matrix_linear_eq_of_matrix_lem_1160 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
      γ'.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) +
        γ'.toBlocks₁₂.map (Int.cast : ℤ → ℂ) * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem matrix_linear_eq_of_matrix_lem_592 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₁.map (Int.cast : ℤ → ℂ) =
      γ'.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) +
        γ'.toBlocks₂₂.map (Int.cast : ℤ → ℂ) * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [toBlocks₁₁, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem matrix_linear_eq_of_matrix_lem_266 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
      γ'.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) +
        γ'.toBlocks₂₂.map (Int.cast : ℤ → ℂ) * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem matrix_linear_eq_of_matrix_lem_960 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_42 (γ' * γ) τ =
      γ'.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * matrixMatrixDef_42 γ τ +
        γ'.toBlocks₁₂.map (Int.cast : ℤ → ℂ) * matrixMatrixDef_46 γ τ := by
  simp only [matrixMatrixDef_42, matrixMatrixDef_46, matrix_linear_eq_of_matrix_lem_320, matrix_linear_eq_of_matrix_lem_1160]
  noncomm_ring

private theorem matrix_linear_eq_of_matrix_lem_1024 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_46 (γ' * γ) τ =
      γ'.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * matrixMatrixDef_42 γ τ +
        γ'.toBlocks₂₂.map (Int.cast : ℤ → ℂ) * matrixMatrixDef_46 γ τ := by
  simp only [matrixMatrixDef_42, matrixMatrixDef_46, matrix_linear_eq_of_matrix_lem_592, matrix_linear_eq_of_matrix_lem_266]
  noncomm_ring

private theorem matrix_linear_eq_of_matrix_det_lem_132 {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (matrixMatrixDef_46 γ τ).det) :
    matrixMatrixDef_50 (γ' * γ) τ = matrixMatrixDef_50 γ' (matrixMatrixDef_50 γ τ) := by
  have hN : matrixMatrixDef_42 γ τ = matrixMatrixDef_50 γ τ * matrixMatrixDef_46 γ τ := by
    rw [matrixMatrixDef_50, Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.mul_one]
  have e₁ : matrixMatrixDef_42 (γ' * γ) τ =
      matrixMatrixDef_42 γ' (matrixMatrixDef_50 γ τ) * matrixMatrixDef_46 γ τ := by
    rw [matrix_linear_eq_of_matrix_lem_960, hN]
    generalize matrixMatrixDef_46 γ τ = P
    rw [matrixMatrixDef_42]
    noncomm_ring
  have e₂ : matrixMatrixDef_46 (γ' * γ) τ =
      matrixMatrixDef_46 γ' (matrixMatrixDef_50 γ τ) * matrixMatrixDef_46 γ τ := by
    rw [matrix_linear_eq_of_matrix_lem_1024, hN]
    generalize matrixMatrixDef_46 γ τ = P
    rw [matrixMatrixDef_46]
    noncomm_ring
  show matrixMatrixDef_42 (γ' * γ) τ * (matrixMatrixDef_46 (γ' * γ) τ)⁻¹ =
    matrixMatrixDef_42 γ' (matrixMatrixDef_50 γ τ) *
      (matrixMatrixDef_46 γ' (matrixMatrixDef_50 γ τ))⁻¹
  rw [e₁, e₂, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixMatrixDef_46 γ τ),
    mul_nonsing_inv _ h, Matrix.one_mul]

theorem matrix_linear_eq_lem_14128 : IsMatrixDetMemPred8 := by
  intro g γ hγ τ hτ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := matrix_linear_eq_zero_of_matrix_lem_60 (matrix_linear_eq_of_matrix_lem_1290 hγ)
  have h_norm_lt_hyp_26 := det_prop_of_matrix_lem (A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))
    (B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)) (C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))
    (D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) h₁ h₂ h₃ h₄ (matrix_linear_eq_of_matrix_lem_18 _)
    (matrix_linear_eq_of_matrix_lem_18 _) (matrix_linear_eq_of_matrix_lem_18 _) (matrix_linear_eq_of_matrix_lem_18 _) hτ
  exact ⟨h_norm_lt_hyp_26.1, h_norm_lt_hyp_26.2, fun γ' _ => matrix_linear_eq_of_matrix_det_lem_132 h_norm_lt_hyp_26.1⟩

end Arithmetic2.AbelianHeights
