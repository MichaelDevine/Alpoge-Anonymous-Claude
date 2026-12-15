module
public import Proofs.AbelianHeights.Siegel
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixMatrixDef_260 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def matrixMatrixDef_150 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (matrixMatrixDef_260 γ τ)⁻¹

private def matrixMatrixDef_116 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)

private lemma matrix_linear_eq_of_matrix_lem_362 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_150 γ τ = matrixMatrixDef_116 γ τ * (matrixMatrixDef_260 γ τ)⁻¹ := rfl

private def imC (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Z.map Complex.im).map ((↑) : ℝ → ℂ)

private lemma matrix_linear_eq_of_matrix_lem_352 {R : Type*} [CommRing R] {A B C D σ τ : Matrix (Fin g) (Fin g) R}
    (h₁ : Aᵀ * C = Cᵀ * A) (h₂ : Bᵀ * D = Dᵀ * B) (h₃ : Aᵀ * D - Cᵀ * B = 1) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have h₄ : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose h₃
  calc _ = σ * (Cᵀ * A - Aᵀ * C) * τ - σ * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * τ
        + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = τ - σ := by rw [h₁, h₂, h₃, h₄, sub_self, sub_self]; noncomm_ring

private lemma matrix_linear_eq_of_matrix_lem_702 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) -
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) = 1 := by
  rw [← fromBlocks_toBlocks γ, SymplecticGroup.fromBlocks_mem_iff] at hγ
  obtain ⟨h₁, h₂, h₃⟩ := hγ
  have e : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      (X.map ((↑) : ℤ → ℂ))ᵀ * Y.map ((↑) : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix (Xᵀ * Y) := by
    intro X Y
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, e, h₁]
  · rw [e, e, h₂]
  · rw [e, e, ← map_sub, h₃, map_one]

private lemma matrix_linear_eq_of_matrix_lem_18 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map ((↑) : ℤ → ℂ))ᴴ = (X.map ((↑) : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private lemma matrix_linear_eq_of_matrix_lem_844 {Z : Matrix (Fin g) (Fin g) ℂ} (IsConvexMeasureExistsPred82 : Z.IsSymm) :
    Z - Zᴴ = (2 * I) • imC Z := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, IsConvexMeasureExistsPred82.apply i j]
  apply Complex.ext
  · simp [imC]
  · simp [imC]; ring

private lemma matrix_linear_eq_of_matrix_lem_1154 (Z : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    (star w ⬝ᵥ (imC Z *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, imC, Complex.re_sum, map_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma matrix_linear_lt_of_matrix_lem_20 {Z : Matrix (Fin g) (Fin g) ℂ} (IsConvexMeasureExistsPred82 : (Z.map Complex.im).PosDef)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (imC Z *ᵥ w)).re := by
  rw [matrix_linear_eq_of_matrix_lem_1154]
  have q : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ ((Z.map Complex.im) *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (IsConvexMeasureExistsPred82.dotProduct_mulVec_pos hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    have := IsConvexMeasureExistsPred82.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).re)]
  · have := IsConvexMeasureExistsPred82.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).im)]

private lemma matrix_linear_eq_of_matrix_lem_1088 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixMatrixDef_260 γ τ)ᴴ * matrixMatrixDef_116 γ τ - (matrixMatrixDef_116 γ τ)ᴴ * matrixMatrixDef_260 γ τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := matrix_linear_eq_of_matrix_lem_702 hγ
  simp only [matrixMatrixDef_260, matrixMatrixDef_116, conjTranspose_add, conjTranspose_mul, matrix_linear_eq_of_matrix_lem_18]
  exact matrix_linear_eq_of_matrix_lem_352 h₁ h₂ h₃

private lemma matrix_linear_eq_of_matrix_lem_1404 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (matrixMatrixDef_260 γ τ)ᵀ * matrixMatrixDef_116 γ τ = (matrixMatrixDef_116 γ τ)ᵀ * matrixMatrixDef_260 γ τ := by
  obtain ⟨h₁, h₂, h₃⟩ := matrix_linear_eq_of_matrix_lem_702 hγ
  have := matrix_linear_eq_of_matrix_lem_352 (σ := τ) (τ := τ) h₁ h₂ h₃
  rw [sub_self, sub_eq_zero] at this
  simpa only [matrixMatrixDef_260, matrixMatrixDef_116, transpose_add, transpose_mul, hτ.eq] using this

theorem det_ne_zero_of_matrix_lem_46 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    (matrixMatrixDef_260 γ τ).det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_61964⟩ := exists_mulVec_eq_zero_iff.2 diff_det_eq_of_matrix_lem_6
  have key := matrix_linear_eq_of_matrix_lem_1088 hγ τ
  rw [matrix_linear_eq_of_matrix_lem_844 hτ.1] at key
  have h0 : star v ⬝ᵥ (((matrixMatrixDef_260 γ τ)ᴴ * matrixMatrixDef_116 γ τ - (matrixMatrixDef_116 γ τ)ᴴ * matrixMatrixDef_260 γ τ) *ᵥ v)
      = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h_step_hyp_61964, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, h_step_hyp_61964, star_zero, zero_dotProduct]
  rw [key, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · simp at h0
  · have := matrix_linear_lt_of_matrix_lem_20 hτ.2 core_arithmetic_eq_lem_15176
    rw [h0] at this
    simp at this

private lemma matrix_linear_prop_of_matrix_lem_152 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    (matrixMatrixDef_150 γ τ).IsSymm := by
  have hM : IsUnit (matrixMatrixDef_260 γ τ).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_46 hγ hτ)
  have h_step_hyp_15548 : IsUnit (matrixMatrixDef_260 γ τ)ᵀ.det := by rwa [det_transpose]
  have h := matrix_linear_eq_of_matrix_lem_1404 hγ hτ.1
  rw [IsSymm, matrix_linear_eq_of_matrix_lem_362, transpose_mul, transpose_nonsing_inv]
  calc ((matrixMatrixDef_260 γ τ)ᵀ)⁻¹ * (matrixMatrixDef_116 γ τ)ᵀ
      = ((matrixMatrixDef_260 γ τ)ᵀ)⁻¹ * ((matrixMatrixDef_116 γ τ)ᵀ * matrixMatrixDef_260 γ τ) * (matrixMatrixDef_260 γ τ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = ((matrixMatrixDef_260 γ τ)ᵀ)⁻¹ * ((matrixMatrixDef_260 γ τ)ᵀ * matrixMatrixDef_116 γ τ) * (matrixMatrixDef_260 γ τ)⁻¹ := by
        rw [h]
    _ = matrixMatrixDef_116 γ τ * (matrixMatrixDef_260 γ τ)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ h_step_hyp_15548, Matrix.one_mul]

private lemma matrix_linear_eq_of_matrix_lem_138 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    imC (matrixMatrixDef_150 γ τ) = ((matrixMatrixDef_260 γ τ)⁻¹)ᴴ * imC τ * (matrixMatrixDef_260 γ τ)⁻¹ := by
  have hM : IsUnit (matrixMatrixDef_260 γ τ).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_46 hγ hτ)
  have h1 : ∀ X : Matrix (Fin g) (Fin g) ℂ,
      ((matrixMatrixDef_260 γ τ)⁻¹)ᴴ * ((matrixMatrixDef_260 γ τ)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hM, conjTranspose_one,
      Matrix.one_mul]
  have key := matrix_linear_eq_of_matrix_lem_1088 hγ τ
  rw [matrix_linear_eq_of_matrix_lem_844 hτ.1] at key
  have e : (2 * I) • imC (matrixMatrixDef_150 γ τ) =
      (2 * I) • (((matrixMatrixDef_260 γ τ)⁻¹)ᴴ * imC τ * (matrixMatrixDef_260 γ τ)⁻¹) := by
    calc (2 * I) • imC (matrixMatrixDef_150 γ τ) = matrixMatrixDef_150 γ τ - (matrixMatrixDef_150 γ τ)ᴴ :=
          (matrix_linear_eq_of_matrix_lem_844 (matrix_linear_prop_of_matrix_lem_152 hγ hτ)).symm
      _ = ((matrixMatrixDef_260 γ τ)⁻¹)ᴴ * ((matrixMatrixDef_260 γ τ)ᴴ * matrixMatrixDef_116 γ τ -
            (matrixMatrixDef_116 γ τ)ᴴ * matrixMatrixDef_260 γ τ) * (matrixMatrixDef_260 γ τ)⁻¹ := by
          simp only [matrix_linear_eq_of_matrix_lem_362, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            mul_nonsing_inv _ hM, Matrix.mul_one, h1]
      _ = (2 * I) • (((matrixMatrixDef_260 γ τ)⁻¹)ᴴ * imC τ * (matrixMatrixDef_260 γ τ)⁻¹) := by
          rw [key, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ (by simp) e

theorem matrix_linear_prop_of_matrix_lem_216 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) : Siegel (matrixMatrixDef_150 γ τ) := by
  refine ⟨matrix_linear_prop_of_matrix_lem_152 hγ hτ, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (matrix_linear_prop_of_matrix_lem_152 hγ hτ).map _
  · have hM : IsUnit (matrixMatrixDef_260 γ τ).det :=
      isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_46 hγ hτ)
    have hw : (matrixMatrixDef_260 γ τ)⁻¹ *ᵥ (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      have h2 := congrArg (matrixMatrixDef_260 γ τ *ᵥ ·) h0
      simp only [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec, mulVec_zero] at h2
      funext i
      simpa using congrFun h2 i
    have hpos := matrix_linear_lt_of_matrix_lem_20 hτ.2 hw
    have e := matrix_linear_eq_of_matrix_lem_1154 (matrixMatrixDef_150 γ τ) (fun i => (x i : ℂ))
    rw [matrix_linear_eq_of_matrix_lem_138 hγ hτ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at e
    simp only [Complex.ofReal_re, Complex.ofReal_im] at e
    rw [e] at hpos
    rw [star_trivial]
    simpa using hpos

theorem det_norm_eq_of_matrix_lem_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ((matrixMatrixDef_150 γ τ).map Complex.im).det * ‖(matrixMatrixDef_260 γ τ).det‖ ^ 2 = (τ.map Complex.im).det := by
  have hM : IsUnit (matrixMatrixDef_260 γ τ).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_46 hγ hτ)
  have diff_det_eq_of_matrix_lem_6 : ∀ Z : Matrix (Fin g) (Fin g) ℂ, ((Z.map Complex.im).det : ℂ) = (imC Z).det :=
    fun Z => Complex.ofRealHom.map_det _
  have hinv : (matrixMatrixDef_260 γ τ)⁻¹.det * (matrixMatrixDef_260 γ τ).det = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hM, det_one]
  have hs : starRingEnd ℂ (matrixMatrixDef_260 γ τ)⁻¹.det * starRingEnd ℂ (matrixMatrixDef_260 γ τ).det = 1 := by
    rw [← map_mul, hinv, map_one]
  apply Complex.ofReal_injective
  push_cast
  rw [diff_det_eq_of_matrix_lem_6, diff_det_eq_of_matrix_lem_6, matrix_linear_eq_of_matrix_lem_138 hγ hτ, det_mul, det_mul, det_conjTranspose, ← Complex.mul_conj',
    Complex.star_def]
  linear_combination (imC τ).det * (starRingEnd ℂ (matrixMatrixDef_260 γ τ)⁻¹.det *
    starRingEnd ℂ (matrixMatrixDef_260 γ τ).det) * hinv + (imC τ).det * hs

end Arithmetic2.AbelianHeights
