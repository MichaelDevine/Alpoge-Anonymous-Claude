module
public import Proofs.MvPolynomial.MvpolyMatrixDet64

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex ComplexConjugate

variable {g : ℕ}

private lemma eq_zero_of_matrix_lem_29 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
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

private abbrev matrixComplexDef_206 (P : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  P.map (Int.cast : ℤ → ℂ)

private lemma eq_of_matrix_lem_236 (P Q : Matrix (Fin g) (Fin g) ℤ) :
    matrixComplexDef_206 (P * Q) = matrixComplexDef_206 P * matrixComplexDef_206 Q := by
  ext i j; simp [Matrix.mul_apply]

private lemma eq_of_matrix_lem_575 {P Q R S Z : Matrix (Fin g) (Fin g) ℤ}
    (h : Pᵀ * Q - Rᵀ * S = Z) : (matrixComplexDef_206 P)ᵀ * matrixComplexDef_206 Q - (matrixComplexDef_206 R)ᵀ * matrixComplexDef_206 S = matrixComplexDef_206 Z := by
  subst h; ext i j; simp [Matrix.mul_apply]

private lemma eq_of_matrix_lem_261 (P : Matrix (Fin g) (Fin g) ℤ) :
    (matrixComplexDef_206 P)ᴴ = (matrixComplexDef_206 P)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma aux_eq_lem_1650 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    X - Xᴴ = (2 * I) • (X.map Complex.im).map (Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, hX.apply, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast; ring

private lemma det_complex_eq_of_matrix_lem_9 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (matrixComplexDef_19 γ τ).det) (hW : (matrixComplexDef_22 γ τ).IsSymm) :
    ((matrixComplexDef_22 γ τ).map Complex.im).det *
      Complex.normSq (matrixComplexDef_19 γ τ).det = (τ.map Complex.im).det := by
  obtain ⟨r1, r2, aux_sym_1252, aux_sym_8663⟩ := eq_zero_of_matrix_lem_29 hγ
  have c1 := eq_of_matrix_lem_575 r1
  have c2 := eq_of_matrix_lem_575 r2
  have aux_sym_10146 := eq_of_matrix_lem_575 aux_sym_1252
  have aux_sym_10046 := eq_of_matrix_lem_575 aux_sym_8663
  set M := matrixComplexDef_19 γ τ with h_step_20107
  set N := matrixComplexDef_17 γ τ with h_step_50861
  set W := matrixComplexDef_22 γ τ with h_step_33335
  have aux_sym_6324 : W * M = N := by
    rw [h_step_33335, matrixComplexDef_22, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  have hMN : Mᴴ * N - Nᴴ * M = τ - τᴴ := by
    have e1 : Mᴴ = τᴴ * (matrixComplexDef_206 γ.toBlocks₂₁)ᵀ + (matrixComplexDef_206 γ.toBlocks₂₂)ᵀ := by
      rw [h_step_20107, matrixComplexDef_19, conjTranspose_add, conjTranspose_mul,
        eq_of_matrix_lem_261, eq_of_matrix_lem_261]
    have e2 : Nᴴ = τᴴ * (matrixComplexDef_206 γ.toBlocks₁₁)ᵀ + (matrixComplexDef_206 γ.toBlocks₁₂)ᵀ := by
      rw [h_step_50861, matrixComplexDef_17, conjTranspose_add, conjTranspose_mul,
        eq_of_matrix_lem_261, eq_of_matrix_lem_261]
    have aux_sym_7858 : Mᴴ * N - Nᴴ * M =
        τᴴ * ((matrixComplexDef_206 γ.toBlocks₂₁)ᵀ * matrixComplexDef_206 γ.toBlocks₁₁ -
          (matrixComplexDef_206 γ.toBlocks₁₁)ᵀ * matrixComplexDef_206 γ.toBlocks₂₁) * τ +
        τᴴ * ((matrixComplexDef_206 γ.toBlocks₂₁)ᵀ * matrixComplexDef_206 γ.toBlocks₁₂ -
          (matrixComplexDef_206 γ.toBlocks₁₁)ᵀ * matrixComplexDef_206 γ.toBlocks₂₂) +
        ((matrixComplexDef_206 γ.toBlocks₂₂)ᵀ * matrixComplexDef_206 γ.toBlocks₁₁ -
          (matrixComplexDef_206 γ.toBlocks₁₂)ᵀ * matrixComplexDef_206 γ.toBlocks₂₁) * τ +
        ((matrixComplexDef_206 γ.toBlocks₂₂)ᵀ * matrixComplexDef_206 γ.toBlocks₁₂ -
          (matrixComplexDef_206 γ.toBlocks₁₂)ᵀ * matrixComplexDef_206 γ.toBlocks₂₂) := by
      rw [e1, e2, h_step_20107, h_step_50861, matrixComplexDef_19, matrixComplexDef_17]
      noncomm_ring
    rw [aux_sym_7858, c1, c2, aux_sym_10146, aux_sym_10046]
    have z : matrixComplexDef_206 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
    have o : matrixComplexDef_206 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 := by ext i j; simp [one_apply]
    have n : matrixComplexDef_206 (-1 : Matrix (Fin g) (Fin g) ℤ) = -1 := by ext i j; simp [one_apply]
    rw [z, o, n]
    noncomm_ring
  have key : Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M =
      (τ.map Complex.im).map Complex.ofReal := by
    have h_step_17376 : (2 * I : ℂ) ≠ 0 := by simp
    have : (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M) =
        (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := by
      calc (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M)
          = Mᴴ * ((2 * I) • (W.map Complex.im).map Complex.ofReal) * M := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Mᴴ * (W - Wᴴ) * M := by rw [aux_eq_lem_1650 hW]
        _ = Mᴴ * N - Nᴴ * M := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mᴴ W, aux_sym_6324,
              ← conjTranspose_mul, aux_sym_6324]
        _ = τ - τᴴ := hMN
        _ = (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := aux_eq_lem_1650 hτ
    exact smul_right_injective _ h_step_17376 this
  have aux_sym_6395 := congrArg Matrix.det key
  rw [det_mul, det_mul, det_conjTranspose] at aux_sym_6395
  have h_step_2610 : ((W.map Complex.im).map Complex.ofReal).det = ((W.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have h_step_5276 : ((τ.map Complex.im).map Complex.ofReal).det = ((τ.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [h_step_2610, h_step_5276] at aux_sym_6395
  apply Complex.ofReal_injective
  push_cast
  rw [← aux_sym_6395, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private def matrixDef_279 (U V S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ (S * V) 0 V

private lemma mem_of_matrix_lem_23 {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (hS : Sᵀ = S) : matrixDef_279 U V S ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, matrixDef_279, J, fromBlocks_transpose, fromBlocks_multiply,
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

private lemma eq_of_matrix_complex_lem_147 {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 (matrixDef_279 U V S) τ = matrixComplexDef_206 Uᵀ * τ * matrixComplexDef_206 U + matrixComplexDef_206 S := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  have hinv : (matrixComplexDef_206 V)⁻¹ = matrixComplexDef_206 U := by
    apply Matrix.inv_eq_left_inv
    rw [← eq_of_matrix_lem_236, hUV]; ext i j; simp [one_apply]
  have hVU' : matrixComplexDef_206 V * matrixComplexDef_206 U = 1 := by
    rw [← eq_of_matrix_lem_236, hVU]; ext i j; simp [one_apply]
  have h0 : matrixComplexDef_206 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
  simp only [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19, matrixDef_279,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change (matrixComplexDef_206 Uᵀ * τ + matrixComplexDef_206 (S * V)) * (matrixComplexDef_206 0 * τ + matrixComplexDef_206 V)⁻¹ = _
  rw [h0, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, eq_of_matrix_lem_236, Matrix.mul_assoc (matrixComplexDef_206 S),
    hVU', Matrix.mul_one]

private def matrixDef_247 (k : Fin g) (a b : ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal fun i => if i = k then a else b

private def matrixDef_104 (k : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (matrixDef_247 k 0 1) (matrixDef_247 k (-1) 0) (matrixDef_247 k 1 0) (matrixDef_247 k 0 1)

private lemma aux_mem_lem_730 (k : Fin g) :
    matrixDef_104 k ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, matrixDef_104, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [matrixDef_247, diagonal_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> simp [diagonal_apply, one_apply] <;> split_ifs <;> simp_all

private lemma det_eq_of_matrix_complex_lem_7 (k : Fin g) (hk : k.val = 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixComplexDef_19 (matrixDef_104 k) τ).det = τ k k := by
  have entry : ∀ i j, matrixComplexDef_19 (matrixDef_104 k) τ i j =
      (if i = k then τ i j else 0) + (if i = j ∧ i ≠ k then 1 else 0) := by
    intro i j
    simp only [matrixComplexDef_19, matrixDef_104, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, matrixDef_247]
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

private lemma complex_of_matrix_lem_8 (P : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixComplexDef_206 Pᵀ * τ * matrixComplexDef_206 P).map Complex.im =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * τ.map Complex.im * P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma le_of_matrix_det_lem_43 (h_step_16885 : matrixDetComplexDef_61) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ)
    (hmax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((matrixComplexDef_22 γ τ).map Complex.im).det ≤ (τ.map Complex.im).det)
    (k : Fin g) (hk : k.val = 0) (aux_sym_8919 : |(τ k k).re| ≤ 1 / 2) : 1 / 2 ≤ (τ k k).im := by
  have hσ := aux_mem_lem_730 k
  obtain ⟨hunit, h_step_16678, -⟩ := h_step_16885 g _ hσ τ hτ
  have aux_sym_8526 := det_complex_eq_of_matrix_lem_9 hσ hτ.1 hunit h_step_16678.1
  rw [det_eq_of_matrix_complex_lem_7 k hk] at aux_sym_8526
  have h1 := hmax _ hσ
  have hp1 : 0 < ((matrixComplexDef_22 (matrixDef_104 k) τ).map Complex.im).det :=
    h_step_16678.2.det_pos
  have hns : 1 ≤ Complex.normSq (τ k k) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hp1]
  have hpos : 0 < (τ k k).im := hτ.2.diag_pos (i := k)
  rw [Complex.normSq_apply] at hns
  have h_step_32956 : (τ k k).re * (τ k k).re ≤ 1 / 4 := by
    have := abs_le.mp aux_sym_8919
    nlinarith
  nlinarith

theorem aux_lem_15900 : auxDef_6685 := by
  intro h_step_16885 h_step_26780 hMax g
  obtain ⟨aux_sym_3979, hcM, hM⟩ := h_step_26780 g
  refine ⟨min aux_sym_3979 (1 / 2), lt_min hcM (by norm_num), fun τ hτ => ?_⟩
  obtain ⟨γ₀, h_step_41139, hmax⟩ := hMax g τ hτ
  have h_step_2263 : AuxNs1421 (matrixComplexDef_22 γ₀ τ) := (h_step_16885 g γ₀ h_step_41139 τ hτ).2.1
  obtain ⟨U, hU, h_step_4127⟩ := hM ((matrixComplexDef_22 γ₀ τ).map Complex.im) h_step_2263.2
  simp only at h_step_4127
  obtain ⟨h_step_3314, hoff, h_step_30468⟩ := h_step_4127
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  set τ₁ := matrixComplexDef_22 γ₀ τ with hτ₁
  set τ' := matrixComplexDef_206 Uᵀ * τ₁ * matrixComplexDef_206 U with hτ'
  have h_step_40620 : τ'ᵀ = τ' := by
    have e1 : (matrixComplexDef_206 U)ᵀ = matrixComplexDef_206 Uᵀ := by ext; simp
    have e2 : (matrixComplexDef_206 Uᵀ)ᵀ = matrixComplexDef_206 U := by ext; simp
    rw [hτ', transpose_mul, transpose_mul, h_step_2263.1.eq, e1, e2, Matrix.mul_assoc]
  set S : Matrix (Fin g) (Fin g) ℤ := fun i j => -round ((τ' i j).re) with h_step_38171
  have hS : Sᵀ = S := by
    ext i j
    have := congrFun (congrFun h_step_40620 i) j
    simp only [transpose_apply] at this
    show -round (τ' j i).re = -round (τ' i j).re
    rw [this]
  have h_step_24658 := mem_of_matrix_lem_23 hVU hS
  have hγ := mul_mem h_step_24658 h_step_41139
  refine ⟨_, hγ, ?_⟩
  have hcomp : matrixComplexDef_22 (matrixDef_279 U U⁻¹ S * γ₀) τ = τ' + matrixComplexDef_206 S := by
    rw [(h_step_16885 g γ₀ h_step_41139 τ hτ).2.2 _ h_step_24658, eq_of_matrix_complex_lem_147 hVU]
  set τ₂ := matrixComplexDef_22 (matrixDef_279 U U⁻¹ S * γ₀) τ with hτ₂
  have h_step_7429 : AuxNs1421 τ₂ := (h_step_16885 g _ hγ τ hτ).2.1
  have hY : τ₂.map Complex.im =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * τ₁.map Complex.im * U.map (Int.cast : ℤ → ℝ) := by
    rw [hcomp, ← complex_of_matrix_lem_8 U τ₁]
    ext i j
    simp [hτ']
  have aux_sym_6395 : (τ₂.map Complex.im).det = (τ₁.map Complex.im).det := by
    have hdU : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hY, det_mul, det_mul, det_transpose, hdU]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have h_step_55985 : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((matrixComplexDef_22 γ τ₂).map Complex.im).det ≤ (τ₂.map Complex.im).det := by
    intro γ' hγ'
    rw [← (h_step_16885 g _ hγ τ hτ).2.2 γ' hγ', aux_sym_6395]
    exact hmax _ (mul_mem hγ' hγ)
  have aux_sym_8919 : ∀ i j, |(τ₂ i j).re| ≤ 1 / 2 := by
    intro i j
    rw [hcomp]
    have := abs_sub_round (τ' i j).re
    have e : matrixComplexDef_206 S i j = ((-round (τ' i j).re : ℤ) : ℂ) := rfl
    rw [Matrix.add_apply, e, Complex.add_re, Complex.intCast_re]
    push_cast
    simpa [sub_eq_add_neg] using this
  rw [← hY] at h_step_3314 hoff h_step_30468
  simp only [Matrix.map_apply] at h_step_3314 hoff
  have h_step_35130 : ∀ i : Fin g, 1 / 2 ≤ (τ₂ i i).im := by
    intro i
    have hk : (⟨0, i.pos⟩ : Fin g).val = 0 := rfl
    have := le_of_matrix_det_lem_43 h_step_16885 h_step_7429 h_step_55985 ⟨0, i.pos⟩ hk (aux_sym_8919 _ _)
    exact this.trans (h_step_3314 _ _ (by rw [Fin.le_def]; exact Nat.zero_le _))
  have hsym : ∀ i j, (τ₂ j i).im = (τ₂ i j).im := fun i j => by rw [h_step_7429.1.apply]
  have hc1 : min aux_sym_3979 (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨fun i => (min_le_right _ _).trans (h_step_35130 i), fun i j => ?_, fun m => ?_, aux_sym_8919⟩
  · have key : |(τ₂ i j).im| ≤ min (τ₂ i i).im (τ₂ j j).im := by
      rcases lt_trichotomy i j with h | h | h
      · have h1 := hoff i j h
        have h2 := h_step_3314 i j h.le
        have h3 := h_step_35130 i
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
      · subst h
        rw [abs_of_pos (by linarith [h_step_35130 i]), min_self]
      · have h1 := hoff j i h
        have h2 := h_step_3314 j i h.le
        have h3 := h_step_35130 j
        rw [hsym] at h1
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans key
  · have hs : 0 ≤ ∑ i, (τ₂ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [h_step_35130 i]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (h_step_30468 m)

end aux_sym_5167.aux_sym_6953
