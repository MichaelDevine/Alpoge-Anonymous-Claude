module
public import Proofs.NumberField.NumberFieldMatrixDet20
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixComplexDef_177 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def matrixComplexDef_92 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (matrixComplexDef_177 γ τ)⁻¹

private def matrixComplexDef_66 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)

private lemma eq_of_matrix_complex_lem_74 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_92 γ τ = matrixComplexDef_66 γ τ * (matrixComplexDef_177 γ τ)⁻¹ := rfl

private def imC (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Z.map Complex.im).map ((↑) : ℝ → ℂ)

private lemma eq_of_matrix_lem_210 {R : Type*} [CommRing R] {A B C D σ τ : Matrix (Fin g) (Fin g) R}
    (h₁ : Aᵀ * C = Cᵀ * A) (h₂ : Bᵀ * D = Dᵀ * B) (h₃ : Aᵀ * D - Cᵀ * B = 1) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have h₄ : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose h₃
  calc _ = σ * (Cᵀ * A - Aᵀ * C) * τ - σ * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * τ
        + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = τ - σ := by rw [h₁, h₂, h₃, h₄, sub_self, sub_self]; noncomm_ring

private lemma complex_eq_of_matrix_lem_53 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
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

private lemma complex_eq_of_matrix_lem_2 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map ((↑) : ℤ → ℂ))ᴴ = (X.map ((↑) : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private lemma eq_of_matrix_complex_lem_183 {Z : Matrix (Fin g) (Fin g) ℂ} (aux_sym_5944 : Z.IsSymm) :
    Z - Zᴴ = (2 * I) • imC Z := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, aux_sym_5944.apply i j]
  apply Complex.ext
  · simp [imC]
  · simp [imC]; ring

private lemma complex_of_matrix_lem_58 (Z : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    (star w ⬝ᵥ (imC Z *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, imC, Complex.re_sum, map_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma lt_of_matrix_complex_lem_3 {Z : Matrix (Fin g) (Fin g) ℂ} (aux_sym_5944 : (Z.map Complex.im).PosDef)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (imC Z *ᵥ w)).re := by
  rw [complex_of_matrix_lem_58]
  have q : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ ((Z.map Complex.im) *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (aux_sym_5944.dotProduct_mulVec_pos hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    have := aux_sym_5944.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).re)]
  · have := aux_sym_5944.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).im)]

private lemma eq_of_matrix_complex_lem_235 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixComplexDef_177 γ τ)ᴴ * matrixComplexDef_66 γ τ - (matrixComplexDef_66 γ τ)ᴴ * matrixComplexDef_177 γ τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := complex_eq_of_matrix_lem_53 hγ
  simp only [matrixComplexDef_177, matrixComplexDef_66, conjTranspose_add, conjTranspose_mul, complex_eq_of_matrix_lem_2]
  exact eq_of_matrix_lem_210 h₁ h₂ h₃

private lemma eq_of_matrix_complex_lem_291 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (matrixComplexDef_177 γ τ)ᵀ * matrixComplexDef_66 γ τ = (matrixComplexDef_66 γ τ)ᵀ * matrixComplexDef_177 γ τ := by
  obtain ⟨h₁, h₂, h₃⟩ := complex_eq_of_matrix_lem_53 hγ
  have := eq_of_matrix_lem_210 (σ := τ) (τ := τ) h₁ h₂ h₃
  rw [sub_self, sub_eq_zero] at this
  simpa only [matrixComplexDef_177, matrixComplexDef_66, transpose_add, transpose_mul, hτ.eq] using this

theorem det_ne_zero_of_matrix_complex_lem_5 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    (matrixComplexDef_177 γ τ).det ≠ 0 := by
  intro aux_sym_6395
  obtain ⟨v, aux_sym_6589, h_step_54861⟩ := exists_mulVec_eq_zero_iff.2 aux_sym_6395
  have key := eq_of_matrix_complex_lem_235 hγ τ
  rw [eq_of_matrix_complex_lem_183 hτ.1] at key
  have h0 : star v ⬝ᵥ (((matrixComplexDef_177 γ τ)ᴴ * matrixComplexDef_66 γ τ - (matrixComplexDef_66 γ τ)ᴴ * matrixComplexDef_177 γ τ) *ᵥ v)
      = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h_step_54861, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, h_step_54861, star_zero, zero_dotProduct]
  rw [key, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · simp at h0
  · have := lt_of_matrix_complex_lem_3 hτ.2 aux_sym_6589
    rw [h0] at this
    simp at this

private lemma of_matrix_complex_lem_63 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    (matrixComplexDef_92 γ τ).IsSymm := by
  have hM : IsUnit (matrixComplexDef_177 γ τ).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_complex_lem_5 hγ hτ)
  have h_step_13727 : IsUnit (matrixComplexDef_177 γ τ)ᵀ.det := by rwa [det_transpose]
  have h := eq_of_matrix_complex_lem_291 hγ hτ.1
  rw [IsSymm, eq_of_matrix_complex_lem_74, transpose_mul, transpose_nonsing_inv]
  calc ((matrixComplexDef_177 γ τ)ᵀ)⁻¹ * (matrixComplexDef_66 γ τ)ᵀ
      = ((matrixComplexDef_177 γ τ)ᵀ)⁻¹ * ((matrixComplexDef_66 γ τ)ᵀ * matrixComplexDef_177 γ τ) * (matrixComplexDef_177 γ τ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = ((matrixComplexDef_177 γ τ)ᵀ)⁻¹ * ((matrixComplexDef_177 γ τ)ᵀ * matrixComplexDef_66 γ τ) * (matrixComplexDef_177 γ τ)⁻¹ := by
        rw [h]
    _ = matrixComplexDef_66 γ τ * (matrixComplexDef_177 γ τ)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ h_step_13727, Matrix.one_mul]

private lemma eq_of_matrix_complex_lem_21 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    imC (matrixComplexDef_92 γ τ) = ((matrixComplexDef_177 γ τ)⁻¹)ᴴ * imC τ * (matrixComplexDef_177 γ τ)⁻¹ := by
  have hM : IsUnit (matrixComplexDef_177 γ τ).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_complex_lem_5 hγ hτ)
  have h1 : ∀ X : Matrix (Fin g) (Fin g) ℂ,
      ((matrixComplexDef_177 γ τ)⁻¹)ᴴ * ((matrixComplexDef_177 γ τ)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hM, conjTranspose_one,
      Matrix.one_mul]
  have key := eq_of_matrix_complex_lem_235 hγ τ
  rw [eq_of_matrix_complex_lem_183 hτ.1] at key
  have e : (2 * I) • imC (matrixComplexDef_92 γ τ) =
      (2 * I) • (((matrixComplexDef_177 γ τ)⁻¹)ᴴ * imC τ * (matrixComplexDef_177 γ τ)⁻¹) := by
    calc (2 * I) • imC (matrixComplexDef_92 γ τ) = matrixComplexDef_92 γ τ - (matrixComplexDef_92 γ τ)ᴴ :=
          (eq_of_matrix_complex_lem_183 (of_matrix_complex_lem_63 hγ hτ)).symm
      _ = ((matrixComplexDef_177 γ τ)⁻¹)ᴴ * ((matrixComplexDef_177 γ τ)ᴴ * matrixComplexDef_66 γ τ -
            (matrixComplexDef_66 γ τ)ᴴ * matrixComplexDef_177 γ τ) * (matrixComplexDef_177 γ τ)⁻¹ := by
          simp only [eq_of_matrix_complex_lem_74, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            mul_nonsing_inv _ hM, Matrix.mul_one, h1]
      _ = (2 * I) • (((matrixComplexDef_177 γ τ)⁻¹)ᴴ * imC τ * (matrixComplexDef_177 γ τ)⁻¹) := by
          rw [key, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ (by simp) e

theorem of_matrix_complex_lem_95 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) : AuxNs1421 (matrixComplexDef_92 γ τ) := by
  refine ⟨of_matrix_complex_lem_63 hγ hτ, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (of_matrix_complex_lem_63 hγ hτ).map _
  · have hM : IsUnit (matrixComplexDef_177 γ τ).det :=
      isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_complex_lem_5 hγ hτ)
    have hw : (matrixComplexDef_177 γ τ)⁻¹ *ᵥ (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      have h2 := congrArg (matrixComplexDef_177 γ τ *ᵥ ·) h0
      simp only [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec, mulVec_zero] at h2
      funext i
      simpa using congrFun h2 i
    have hpos := lt_of_matrix_complex_lem_3 hτ.2 hw
    have e := complex_of_matrix_lem_58 (matrixComplexDef_92 γ τ) (fun i => (x i : ℂ))
    rw [eq_of_matrix_complex_lem_21 hγ hτ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at e
    simp only [Complex.ofReal_re, Complex.ofReal_im] at e
    rw [e] at hpos
    rw [star_trivial]
    simpa using hpos

theorem det_complex_eq_of_matrix_lem_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    ((matrixComplexDef_92 γ τ).map Complex.im).det * ‖(matrixComplexDef_177 γ τ).det‖ ^ 2 = (τ.map Complex.im).det := by
  have hM : IsUnit (matrixComplexDef_177 γ τ).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_complex_lem_5 hγ hτ)
  have aux_sym_6395 : ∀ Z : Matrix (Fin g) (Fin g) ℂ, ((Z.map Complex.im).det : ℂ) = (imC Z).det :=
    fun Z => Complex.ofRealHom.map_det _
  have hinv : (matrixComplexDef_177 γ τ)⁻¹.det * (matrixComplexDef_177 γ τ).det = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hM, det_one]
  have hs : starRingEnd ℂ (matrixComplexDef_177 γ τ)⁻¹.det * starRingEnd ℂ (matrixComplexDef_177 γ τ).det = 1 := by
    rw [← map_mul, hinv, map_one]
  apply Complex.ofReal_injective
  push_cast
  rw [aux_sym_6395, aux_sym_6395, eq_of_matrix_complex_lem_21 hγ hτ, det_mul, det_mul, det_conjTranspose, ← Complex.mul_conj',
    Complex.star_def]
  linear_combination (imC τ).det * (starRingEnd ℂ (matrixComplexDef_177 γ τ)⁻¹.det *
    starRingEnd ℂ (matrixComplexDef_177 γ τ).det) * hinv + (imC τ).det * hs

end aux_sym_5167.aux_sym_6953
