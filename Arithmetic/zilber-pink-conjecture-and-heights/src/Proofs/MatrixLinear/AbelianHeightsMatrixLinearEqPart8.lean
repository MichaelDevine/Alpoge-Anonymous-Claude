module
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex ComplexConjugate

variable {g : ℕ}

private lemma matrix_linear_eq_zero_of_matrix_lem_60 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = 0 ∧
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ = -1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₁ = 1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; simpa using h1
  · rw [sub_eq_add_neg]; simpa using h2
  · rw [sub_eq_add_neg]; simpa using h3
  · rw [sub_eq_add_neg]; simpa using h4

private abbrev matrixMatrixDef_304 (P : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  P.map (Int.cast : ℤ → ℂ)

private lemma matrix_linear_eq_of_matrix_lem_390 (P Q : Matrix (Fin g) (Fin g) ℤ) :
    matrixMatrixDef_304 (P * Q) = matrixMatrixDef_304 P * matrixMatrixDef_304 Q := by
  ext i j; simp [Matrix.mul_apply]

private lemma matrix_linear_eq_of_matrix_lem_868 {P Q R S Z : Matrix (Fin g) (Fin g) ℤ}
    (h : Pᵀ * Q - Rᵀ * S = Z) : (matrixMatrixDef_304 P)ᵀ * matrixMatrixDef_304 Q - (matrixMatrixDef_304 R)ᵀ * matrixMatrixDef_304 S = matrixMatrixDef_304 Z := by
  subst h; ext i j; simp [Matrix.mul_apply]

private lemma matrix_linear_eq_of_matrix_lem_424 (P : Matrix (Fin g) (Fin g) ℤ) :
    (matrixMatrixDef_304 P)ᴴ = (matrixMatrixDef_304 P)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma matrix_linear_eq_of_matrix_lem_142 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    X - Xᴴ = (2 * I) • (X.map Complex.im).map (Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, hX.apply, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast; ring

private lemma det_eq_of_matrix_lem_170 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (matrixMatrixDef_46 γ τ).det) (hW : (matrixMatrixDef_50 γ τ).IsSymm) :
    ((matrixMatrixDef_50 γ τ).map Complex.im).det *
      Complex.normSq (matrixMatrixDef_46 γ τ).det = (τ.map Complex.im).det := by
  obtain ⟨r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := matrix_linear_eq_zero_of_matrix_lem_60 hγ
  have c1 := matrix_linear_eq_of_matrix_lem_868 r1
  have c2 := matrix_linear_eq_of_matrix_lem_868 r2
  have matrix_linear_eq_lem_12938 := matrix_linear_eq_of_matrix_lem_868 matrix_linear_le_lem_238
  have combinatoricsGraphDef_634 := matrix_linear_eq_of_matrix_lem_868 matrix_linear_le_lem_1950
  set M := matrixMatrixDef_46 γ τ with h_step_hyp_22732
  set N := matrixMatrixDef_42 γ τ with h_step_hyp_57466
  set W := matrixMatrixDef_50 γ τ with h_eq_hyp_5796
  have val_fld_3796 : W * M = N := by
    rw [h_eq_hyp_5796, matrixMatrixDef_50, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  have hMN : Mᴴ * N - Nᴴ * M = τ - τᴴ := by
    have e1 : Mᴴ = τᴴ * (matrixMatrixDef_304 γ.toBlocks₂₁)ᵀ + (matrixMatrixDef_304 γ.toBlocks₂₂)ᵀ := by
      rw [h_step_hyp_22732, matrixMatrixDef_46, conjTranspose_add, conjTranspose_mul,
        matrix_linear_eq_of_matrix_lem_424, matrix_linear_eq_of_matrix_lem_424]
    have e2 : Nᴴ = τᴴ * (matrixMatrixDef_304 γ.toBlocks₁₁)ᵀ + (matrixMatrixDef_304 γ.toBlocks₁₂)ᵀ := by
      rw [h_step_hyp_57466, matrixMatrixDef_42, conjTranspose_add, conjTranspose_mul,
        matrix_linear_eq_of_matrix_lem_424, matrix_linear_eq_of_matrix_lem_424]
    have matrix_linear_eq_lem_9940 : Mᴴ * N - Nᴴ * M =
        τᴴ * ((matrixMatrixDef_304 γ.toBlocks₂₁)ᵀ * matrixMatrixDef_304 γ.toBlocks₁₁ -
          (matrixMatrixDef_304 γ.toBlocks₁₁)ᵀ * matrixMatrixDef_304 γ.toBlocks₂₁) * τ +
        τᴴ * ((matrixMatrixDef_304 γ.toBlocks₂₁)ᵀ * matrixMatrixDef_304 γ.toBlocks₁₂ -
          (matrixMatrixDef_304 γ.toBlocks₁₁)ᵀ * matrixMatrixDef_304 γ.toBlocks₂₂) +
        ((matrixMatrixDef_304 γ.toBlocks₂₂)ᵀ * matrixMatrixDef_304 γ.toBlocks₁₁ -
          (matrixMatrixDef_304 γ.toBlocks₁₂)ᵀ * matrixMatrixDef_304 γ.toBlocks₂₁) * τ +
        ((matrixMatrixDef_304 γ.toBlocks₂₂)ᵀ * matrixMatrixDef_304 γ.toBlocks₁₂ -
          (matrixMatrixDef_304 γ.toBlocks₁₂)ᵀ * matrixMatrixDef_304 γ.toBlocks₂₂) := by
      rw [e1, e2, h_step_hyp_22732, h_step_hyp_57466, matrixMatrixDef_46, matrixMatrixDef_42]
      noncomm_ring
    rw [matrix_linear_eq_lem_9940, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634]
    have z : matrixMatrixDef_304 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
    have o : matrixMatrixDef_304 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 := by ext i j; simp [one_apply]
    have n : matrixMatrixDef_304 (-1 : Matrix (Fin g) (Fin g) ℤ) = -1 := by ext i j; simp [one_apply]
    rw [z, o, n]
    noncomm_ring
  have key : Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M =
      (τ.map Complex.im).map Complex.ofReal := by
    have h_card_ne_zero_hyp_2 : (2 * I : ℂ) ≠ 0 := by simp
    have : (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M) =
        (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := by
      calc (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M)
          = Mᴴ * ((2 * I) • (W.map Complex.im).map Complex.ofReal) * M := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Mᴴ * (W - Wᴴ) * M := by rw [matrix_linear_eq_of_matrix_lem_142 hW]
        _ = Mᴴ * N - Nᴴ * M := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mᴴ W, val_fld_3796,
              ← conjTranspose_mul, val_fld_3796]
        _ = τ - τᴴ := hMN
        _ = (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := matrix_linear_eq_of_matrix_lem_142 hτ
    exact smul_right_injective _ h_card_ne_zero_hyp_2 this
  have diff_det_eq_of_matrix_lem_6 := congrArg Matrix.det key
  rw [det_mul, det_mul, det_conjTranspose] at diff_det_eq_of_matrix_lem_6
  have h_eq_hyp_404 : ((W.map Complex.im).map Complex.ofReal).det = ((W.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have h_det_eq_hyp_4 : ((τ.map Complex.im).map Complex.ofReal).det = ((τ.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [h_eq_hyp_404, h_det_eq_hyp_4] at diff_det_eq_of_matrix_lem_6
  apply Complex.ofReal_injective
  push_cast
  rw [← diff_det_eq_of_matrix_lem_6, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private def matrixMatrixDef_228 (U V S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ (S * V) 0 V

private lemma matrix_linear_mem_of_matrix_lem_38 {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (hS : Sᵀ = S) : matrixMatrixDef_228 U V S ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, matrixMatrixDef_228, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have h1 : (V * U)ᵀ = 1 := by rw [hVU, transpose_one]
  rw [transpose_mul] at h1
  congr 1
  · simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      Matrix.neg_mul, transpose_mul, hS]
    rw [transpose_transpose, Matrix.mul_assoc, hVU, Matrix.mul_one, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
    simp
  · simp [h1]
  · simp [hVU]
  · simp

private lemma matrix_linear_eq_of_matrix_lem_682 {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_50 (matrixMatrixDef_228 U V S) τ = matrixMatrixDef_304 Uᵀ * τ * matrixMatrixDef_304 U + matrixMatrixDef_304 S := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  have hinv : (matrixMatrixDef_304 V)⁻¹ = matrixMatrixDef_304 U := by
    apply Matrix.inv_eq_left_inv
    rw [← matrix_linear_eq_of_matrix_lem_390, hUV]; ext i j; simp [one_apply]
  have hVU' : matrixMatrixDef_304 V * matrixMatrixDef_304 U = 1 := by
    rw [← matrix_linear_eq_of_matrix_lem_390, hVU]; ext i j; simp [one_apply]
  have h0 : matrixMatrixDef_304 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
  simp only [matrixMatrixDef_50, matrixMatrixDef_42, matrixMatrixDef_46, matrixMatrixDef_228,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change (matrixMatrixDef_304 Uᵀ * τ + matrixMatrixDef_304 (S * V)) * (matrixMatrixDef_304 0 * τ + matrixMatrixDef_304 V)⁻¹ = _
  rw [h0, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, matrix_linear_eq_of_matrix_lem_390, Matrix.mul_assoc (matrixMatrixDef_304 S),
    hVU', Matrix.mul_one]

private def matrixDef_638 (k : Fin g) (a b : ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal fun i => if i = k then a else b

private def matrixDef_282 (k : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (matrixDef_638 k 0 1) (matrixDef_638 k (-1) 0) (matrixDef_638 k 1 0) (matrixDef_638 k 0 1)

private lemma matrix_linear_mem_lem_738 (k : Fin g) :
    matrixDef_282 k ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, matrixDef_282, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [matrixDef_638, diagonal_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> simp [diagonal_apply, one_apply] <;> split_ifs <;> simp_all

private lemma det_eq_of_matrix_lem_88 (k : Fin g) (hk : k.val = 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixMatrixDef_46 (matrixDef_282 k) τ).det = τ k k := by
  have entry : ∀ i j, matrixMatrixDef_46 (matrixDef_282 k) τ i j =
      (if i = k then τ i j else 0) + (if i = j ∧ i ≠ k then 1 else 0) := by
    intro i j
    simp only [matrixMatrixDef_46, matrixDef_282, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, matrixDef_638]
    by_cases hik : i = k <;> by_cases hij : i = j <;>
      simp [diagonal_apply, Matrix.add_apply, Matrix.diagonal_mul, hik, hij]
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single k]
    · simp [entry]
    · intro i _ hik; simp [entry, hik]
    · simp
  · intro i j hji
    rw [entry]
    have hik : i ≠ k := by
      rintro rfl
      simp only [id] at hji
      rw [Fin.lt_def, hk] at hji
      omega
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    simp [hik, hij]

private lemma matrix_linear_eq_of_matrix_lem_130 (P : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixMatrixDef_304 Pᵀ * τ * matrixMatrixDef_304 P).map Complex.im =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * τ.map Complex.im * P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma matrix_linear_le_of_matrix_det_lem_46 (h_step_hyp_19088 : IsMatrixDetMemPred8) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ)
    (hmax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((matrixMatrixDef_50 γ τ).map Complex.im).det ≤ (τ.map Complex.im).det)
    (k : Fin g) (hk : k.val = 0) (core_arithmetic_eq_of_has_deriv_lem_2 : |(τ k k).re| ≤ 1 / 2) : 1 / 2 ≤ (τ k k).im := by
  have hσ := matrix_linear_mem_lem_738 k
  obtain ⟨hunit, h_step_hyp_18876, -⟩ := h_step_hyp_19088 g _ hσ τ hτ
  have coreArithmeticDef_2274 := det_eq_of_matrix_lem_170 hσ hτ.1 hunit h_step_hyp_18876.1
  rw [det_eq_of_matrix_lem_88 k hk] at coreArithmeticDef_2274
  have h1 := hmax _ hσ
  have hp1 : 0 < ((matrixMatrixDef_50 (matrixDef_282 k) τ).map Complex.im).det :=
    h_step_hyp_18876.2.det_pos
  have hns : 1 ≤ Complex.normSq (τ k k) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hp1]
  have hpos : 0 < (τ k k).im := hτ.2.diag_pos (i := k)
  rw [Complex.normSq_apply] at hns
  have h_eq_hyp_5738 : (τ k k).re * (τ k k).re ≤ 1 / 4 := by
    have := abs_le.mp core_arithmetic_eq_of_has_deriv_lem_2
    nlinarith
  nlinarith

theorem matrix_linear_eq_lem_6786 : IsMatrixLinearEqPred906 := by
  intro h_step_hyp_19088 h_step_hyp_30342 hMax g
  obtain ⟨matrixDef_390, hcM, hM⟩ := h_step_hyp_30342 g
  refine ⟨min matrixDef_390 (1 / 2), lt_min hcM (by norm_num), fun τ hτ => ?_⟩
  obtain ⟨γ₀, h_step_hyp_46566, hmax⟩ := hMax g τ hτ
  have h_step_hyp_2618 : Siegel (matrixMatrixDef_50 γ₀ τ) := (h_step_hyp_19088 g γ₀ h_step_hyp_46566 τ hτ).2.1
  obtain ⟨U, hU, h_step_hyp_4700⟩ := hM ((matrixMatrixDef_50 γ₀ τ).map Complex.im) h_step_hyp_2618.2
  simp only at h_step_hyp_4700
  obtain ⟨h_eq_hyp_534, hoff, h_step_hyp_34564⟩ := h_step_hyp_4700
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  set τ₁ := matrixMatrixDef_50 γ₀ τ with hτ₁
  set τ' := matrixMatrixDef_304 Uᵀ * τ₁ * matrixMatrixDef_304 U with hτ'
  have h_step_hyp_46012 : τ'ᵀ = τ' := by
    have e1 : (matrixMatrixDef_304 U)ᵀ = matrixMatrixDef_304 Uᵀ := by ext; simp
    have e2 : (matrixMatrixDef_304 Uᵀ)ᵀ = matrixMatrixDef_304 U := by ext; simp
    rw [hτ', transpose_mul, transpose_mul, h_step_hyp_2618.1.eq, e1, e2, Matrix.mul_assoc]
  set S : Matrix (Fin g) (Fin g) ℤ := fun i j => -round ((τ' i j).re) with h_step_hyp_43226
  have hS : Sᵀ = S := by
    ext i j
    have := congrFun (congrFun h_step_hyp_46012 i) j
    simp only [transpose_apply] at this
    show -round (τ' j i).re = -round (τ' i j).re
    rw [this]
  have h_mem_hyp_1934 := matrix_linear_mem_of_matrix_lem_38 hVU hS
  have hγ := mul_mem h_mem_hyp_1934 h_step_hyp_46566
  refine ⟨_, hγ, ?_⟩
  have hcomp : matrixMatrixDef_50 (matrixMatrixDef_228 U U⁻¹ S * γ₀) τ = τ' + matrixMatrixDef_304 S := by
    rw [(h_step_hyp_19088 g γ₀ h_step_hyp_46566 τ hτ).2.2 _ h_mem_hyp_1934, matrix_linear_eq_of_matrix_lem_682 hVU]
  set τ₂ := matrixMatrixDef_50 (matrixMatrixDef_228 U U⁻¹ S * γ₀) τ with hτ₂
  have h_step_hyp_8438 : Siegel τ₂ := (h_step_hyp_19088 g _ hγ τ hτ).2.1
  have hY : τ₂.map Complex.im =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * τ₁.map Complex.im * U.map (Int.cast : ℤ → ℝ) := by
    rw [hcomp, ← matrix_linear_eq_of_matrix_lem_130 U τ₁]
    ext i j
    simp [hτ']
  have diff_det_eq_of_matrix_lem_6 : (τ₂.map Complex.im).det = (τ₁.map Complex.im).det := by
    have hdU : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hY, det_mul, det_mul, det_transpose, hdU]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have h_mem_hyp_4374 : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((matrixMatrixDef_50 γ τ₂).map Complex.im).det ≤ (τ₂.map Complex.im).det := by
    intro γ' hγ'
    rw [← (h_step_hyp_19088 g _ hγ τ hτ).2.2 γ' hγ', diff_det_eq_of_matrix_lem_6]
    exact hmax _ (mul_mem hγ' hγ)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ i j, |(τ₂ i j).re| ≤ 1 / 2 := by
    intro i j
    rw [hcomp]
    have := abs_sub_round (τ' i j).re
    have e : matrixMatrixDef_304 S i j = ((-round (τ' i j).re : ℤ) : ℂ) := rfl
    rw [Matrix.add_apply, e, Complex.add_re, Complex.intCast_re]
    push_cast
    simpa [sub_eq_add_neg] using this
  rw [← hY] at h_eq_hyp_534 hoff h_step_hyp_34564
  simp only [Matrix.map_apply] at h_eq_hyp_534 hoff
  have h_eq_hyp_6100 : ∀ i : Fin g, 1 / 2 ≤ (τ₂ i i).im := by
    intro i
    have hk : (⟨0, i.pos⟩ : Fin g).val = 0 := rfl
    have := matrix_linear_le_of_matrix_det_lem_46 h_step_hyp_19088 h_step_hyp_8438 h_mem_hyp_4374 ⟨0, i.pos⟩ hk (core_arithmetic_eq_of_has_deriv_lem_2 _ _)
    exact this.trans (h_eq_hyp_534 _ _ (by rw [Fin.le_def]; exact Nat.zero_le _))
  have hsym : ∀ i j, (τ₂ j i).im = (τ₂ i j).im := fun i j => by rw [h_step_hyp_8438.1.apply]
  have hc1 : min matrixDef_390 (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨fun i => (min_le_right _ _).trans (h_eq_hyp_6100 i), fun i j => ?_, fun m => ?_, core_arithmetic_eq_of_has_deriv_lem_2⟩
  · have key : |(τ₂ i j).im| ≤ min (τ₂ i i).im (τ₂ j j).im := by
      rcases lt_trichotomy i j with h | h | h
      · have h1 := hoff i j h
        have h2 := h_eq_hyp_534 i j h.le
        have h3 := h_eq_hyp_6100 i
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
      · subst h
        rw [abs_of_pos (by linarith [h_eq_hyp_6100 i]), min_self]
      · have h1 := hoff j i h
        have h2 := h_eq_hyp_534 j i h.le
        have h3 := h_eq_hyp_6100 j
        rw [hsym] at h1
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans key
  · have hs : 0 ≤ ∑ i, (τ₂ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [h_eq_hyp_6100 i]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (h_step_hyp_34564 m)

end Arithmetic2.AbelianHeights
