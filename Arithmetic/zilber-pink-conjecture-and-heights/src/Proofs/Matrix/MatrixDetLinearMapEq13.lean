module
public import Proofs.MvPolynomial.MvpolyMatrixDet64

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem eq_of_matrix_lem_430 (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    complexDef_594 (X *ᵥ v) = X.map (Int.cast : ℤ → ℂ) *ᵥ complexDef_594 v := by
  ext i
  simp [complexDef_594, mulVec, dotProduct]

private theorem aux_eq_lem_14636 (u v : Fin g → ℤ) :
    complexDef_594 (u + v) = complexDef_594 u + complexDef_594 v := by
  ext i
  simp [complexDef_594]

private theorem aux_eq_lem_1150 (u v : Fin g → ℤ) :
    complexDef_594 (u - v) = complexDef_594 u - complexDef_594 v := by
  ext i
  simp [complexDef_594]

private theorem aux_eq_lem_3316 (u : Fin g → ℤ) : complexDef_594 (-u) = -complexDef_594 u := by
  ext i
  simp [complexDef_594]

private theorem complex_eq_lem_276 (u v : Fin g → ℤ) :
    complexDef_594 u ⬝ᵥ complexDef_594 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [complexDef_594, dotProduct]

private theorem aux_eq_lem_2662 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map (Int.cast : ℤ → ℂ) * Y.map (Int.cast : ℤ → ℂ) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private theorem complex_eq_of_matrix_lem_59 {X Y : Matrix (Fin g) (Fin g) ℤ} (h : X = Y) :
    X.map (Int.cast : ℤ → ℂ) = Y.map (Int.cast : ℤ → ℂ) := by
  rw [h]

private theorem eq_of_matrix_lem_332 {R : Type*} [CommRing R]
    (A C : Matrix (Fin g) (Fin g) R) (x y : Fin g → R) :
    (A *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ (Aᵀ * C) *ᵥ y := by
  rw [dotProduct_mulVec x, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec]

private theorem aux_lem_7625 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ ∧
      γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ ∧
      γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ - γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ = 1) ∧
    (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ = γ.toBlocks₁₂ * γ.toBlocks₁₁ᵀ ∧
      γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ ∧
      γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1) := by
  have h₁ := hγ
  have h₂ := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ] at h₁ h₂
  rw [fromBlocks_transpose] at h₂
  rw [SymplecticGroup.fromBlocks_mem_iff] at h₁ h₂
  simp only [transpose_transpose] at h₂
  exact ⟨h₁, h₂⟩

private theorem eq_of_matrix_complex_lem_241 {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have e : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) - (τ - σ) =
      σ * (Cᵀ * A - Aᵀ * C) * τ + σ * (1 - (Aᵀ * D - Cᵀ * B)) +
        (Dᵀ * A - Bᵀ * C - 1) * τ + (Dᵀ * B - Bᵀ * D) := by
    noncomm_ring
  rw [hAC, hAD, hDA, hBD] at e
  simpa [sub_eq_zero] using e

private theorem complex_of_matrix_lem_68 (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    (star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ Y *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ Y *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem complex_ne_zero_of_matrix_lem {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {v : Fin g → ℂ} (aux_sym_6589 : v ≠ 0) : star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v ≠ 0 := by
  intro h
  have aux_sym_8919 := complex_of_matrix_lem_68 Y v
  rw [h, Complex.zero_re] at aux_sym_8919
  have hx := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hy := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at hx hy
  by_cases hxz : (fun i => (v i).re) = 0
  · have hyz : (fun i => (v i).im) ≠ 0 := by
      intro hyz
      apply aux_sym_6589
      funext i
      apply Complex.ext
      · simpa using congrFun hxz i
      · simpa using congrFun hyz i
    have := hY.dotProduct_mulVec_pos hyz
    simp only [star_trivial] at this
    linarith
  · have := hY.dotProduct_mulVec_pos hxz
    simp only [star_trivial] at this
    linarith

private theorem complex_eq_of_matrix_lem_46 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map Complex.im).map (fun t : ℝ => (t : ℂ)) := by
  ext i j
  have hij : τ j i = τ i j := by
    simpa using congrFun (congrFun hτ i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  apply Complex.ext <;> simp; ring

private theorem complex_eq_of_matrix_lem_60 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem det_ne_zero_of_matrix_complex_lem_4 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    (matrixComplexDef_19 γ τ).det ≠ 0 := by
  obtain ⟨⟨hAC, hBD, hAD⟩, -⟩ := aux_lem_7625 hγ
  intro h
  obtain ⟨v, aux_sym_6589, h_step_40344⟩ := exists_mulVec_eq_zero_iff.mpr h
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have h_step_3388 : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, aux_eq_lem_2662, transpose_map] using complex_eq_of_matrix_lem_59 hAC
  have h_step_6193 : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, aux_eq_lem_2662, transpose_map] using complex_eq_of_matrix_lem_59 hBD
  have h_step_53841 : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, aux_eq_lem_2662, transpose_map, Matrix.map_sub] using complex_eq_of_matrix_lem_59 hAD
  have hQ : matrixComplexDef_19 γ τ = C * τ + D := rfl
  have h_step_26224 : (C * τ + D)ᴴ = τᴴ * Cᵀ + Dᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, complex_eq_of_matrix_lem_60, complex_eq_of_matrix_lem_60]
  have h_step_31056 : (A * τ + B)ᴴ = τᴴ * Aᵀ + Bᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, complex_eq_of_matrix_lem_60, complex_eq_of_matrix_lem_60]
  have key := eq_of_matrix_complex_lem_241 h_step_3388 h_step_6193 h_step_53841 τᴴ τ
  rw [← h_step_26224, ← h_step_31056] at key
  rw [hQ] at h_step_40344
  have h0 : star v ⬝ᵥ (τ - τᴴ) *ᵥ v = 0 := by
    rw [← key, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h_step_40344, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, h_step_40344, star_zero, zero_dotProduct]
  rw [complex_eq_of_matrix_lem_46 hτ.1, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  have h_step_17376 : (2 * I : ℂ) ≠ 0 := by simp
  exact complex_ne_zero_of_matrix_lem hτ.2 aux_sym_6589 ((mul_eq_zero.mp h0).resolve_left h_step_17376)

private def matrixComplexDef_32 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * a * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * a * (v ⬝ᵥ z)

private def matrixComplexExpDef_28 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂)) =
      exp (matrixComplexDef_32 a τ (complexDef_594 m₂) z) * f z

private theorem complex_deriv_iff_of_matrix_lem (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) : matrixComplexDerivDef_6 a τ f ↔ Differentiable ℂ f ∧ matrixComplexExpDef_28 a τ f := by
  have h0 : complexDef_594 (0 : Fin g → ℤ) = 0 := by
    ext i
    simp [complexDef_594]
  refine ⟨fun ⟨hd, hf⟩ => ⟨hd, fun m₁ m₂ z => ?_⟩, fun ⟨hd, hf⟩ => ⟨hd, fun m z => ⟨?_, ?_⟩⟩⟩
  · rw [show z + (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂) = z + τ *ᵥ complexDef_594 m₂ + complexDef_594 m₁ by
      abel, (hf m₁ _).1, (hf m₂ z).2]
    rfl
  · simpa [h0, matrixComplexDef_32] using hf m 0 z
  · simpa [h0, matrixComplexDef_32] using hf 0 m z

private theorem exp_iff_of_matrix_complex_lem {a : ℕ} {τ τ' M : Matrix (Fin g) (Fin g) ℂ}
    {ε : Fin g → ℂ} {q : (Fin g → ℂ) → ℂ} (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hM : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂) =
      complexDef_594 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ complexDef_594 (-(C *ᵥ m₁) + D *ᵥ m₂))
    (aux_sym_4200 : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂))) *
          exp (matrixComplexDef_32 a τ' (complexDef_594 (-(C *ᵥ m₁) + D *ᵥ m₂)) (M *ᵥ z + ε)) =
        exp (matrixComplexDef_32 a τ (complexDef_594 m₂) z) * exp (a * q z))
    (hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A *ᵥ m₁ - B *ᵥ m₂ = n₁ ∧ -(C *ᵥ m₁) + D *ᵥ m₂ = n₂)
    (hinv : ∀ w, ∃ z, M *ᵥ z + ε = w) (f : (Fin g → ℂ) → ℂ) :
    matrixComplexExpDef_28 a τ' f ↔ matrixComplexExpDef_28 a τ (fun z => exp (a * q z) * f (M *ᵥ z + ε)) := by
  have hshift : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      M *ᵥ (z + (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂)) + ε = M *ᵥ z + ε +
        (complexDef_594 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ complexDef_594 (-(C *ᵥ m₁) + D *ᵥ m₂)) := by
    intro m₁ m₂ z
    rw [mulVec_add, hM]
    abel
  constructor
  · intro hf m₁ m₂ z
    simp only
    rw [hshift, hf, ← mul_assoc, aux_sym_4200, mul_assoc]
  · intro hF n₁ n₂ w
    obtain ⟨m₁, m₂, rfl, rfl⟩ := hsurj n₁ n₂
    obtain ⟨z, rfl⟩ := hinv w
    have h := hF m₁ m₂ z
    simp only at h
    rw [hshift, ← mul_assoc, ← aux_sym_4200, mul_assoc] at h
    exact mul_left_cancel₀ (exp_ne_zero _) h

private theorem eq_of_matrix_lem_43 {R : Type*} [CommRing R] (X : Matrix (Fin g) (Fin g) R)
    (x y : Fin g → R) : x ⬝ᵥ X *ᵥ y = y ⬝ᵥ Xᵀ *ᵥ x := by
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

private theorem eq_of_matrix_lem_413 {X : Matrix (Fin g) (Fin g) ℤ} (hX : Xᵀ = X)
    (m : Fin g → ℤ) : ∃ k : ℤ, m ⬝ᵥ X *ᵥ m - (fun i => X i i) ⬝ᵥ m = 2 * k := by
  set U : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if i < j then X i j else 0
  have hsymm : ∀ i j, X j i = X i j := fun i j => by
    simpa using congrFun (congrFun hX i) j
  have h_step_15478 : X = U + Uᵀ + diagonal (fun i => X i i) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [U, h, not_lt_of_gt h, h.ne]
    · simp [U]
    · simp [U, h, not_lt_of_gt h, h.ne', hsymm]
  have hUT : m ⬝ᵥ Uᵀ *ᵥ m = m ⬝ᵥ U *ᵥ m := by
    rw [eq_of_matrix_lem_43, transpose_transpose]
  have hXm : m ⬝ᵥ X *ᵥ m = 2 * (m ⬝ᵥ U *ᵥ m) + m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m := by
    conv_lhs => rw [h_step_15478]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hUT]
    ring
  have h_step_16059 : ∀ i, ∃ r : ℤ, m i * (m i - 1) = r + r := fun i => Int.even_mul_pred_self (m i)
  choose r hr using h_step_16059
  have hd : m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m - (fun i => X i i) ⬝ᵥ m =
      2 * ∑ i, X i i * r i := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination X i i * hr i
  exact ⟨m ⬝ᵥ U *ᵥ m + ∑ i, X i i * r i, by rw [hXm]; linear_combination hd⟩

private theorem eq_of_matrix_lem_471 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (m₁ m₂ : Fin g → ℤ) : ∃ k : ℤ,
      (fun i => (Aᵀ * C) i i) ⬝ᵥ m₁ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ +
        (A *ᵥ m₁ - B *ᵥ m₂) ⬝ᵥ (-(C *ᵥ m₁) + D *ᵥ m₂) = 2 * k := by
  obtain ⟨k₁, hk₁⟩ := eq_of_matrix_lem_413 (X := Aᵀ * C)
    (by rw [transpose_mul, transpose_transpose, hAC]) m₁
  obtain ⟨k₂, hk₂⟩ := eq_of_matrix_lem_413 (X := Bᵀ * D)
    (by rw [transpose_mul, transpose_transpose, hBD]) m₂
  have hswap : m₂ ⬝ᵥ (Bᵀ * C) *ᵥ m₁ = m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [eq_of_matrix_lem_43, transpose_mul, transpose_transpose]
  have h_step_40352 : m₁ ⬝ᵥ (Aᵀ * D) *ᵥ m₂ = m₁ ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [show Aᵀ * D = 1 + Cᵀ * B by rw [← hAD]; abel, add_mulVec, one_mulVec, dotProduct_add]
  refine ⟨-k₁ - k₂ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂, ?_⟩
  simp only [sub_dotProduct, dotProduct_add, dotProduct_neg, eq_of_matrix_lem_332]
  linear_combination -hk₁ + h_step_40352 + hswap - hk₂

private def matrixComplexDef_106 (S : Matrix (Fin g) (Fin g) ℂ) (e d z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * ((z + e) ⬝ᵥ S *ᵥ (z + e))) + Real.pi * I * (d ⬝ᵥ z)

private theorem of_matrix_complex_lem_64 {τ τ' S aux_sym_8813 : Matrix (Fin g) (Fin g) ℂ} (a : ℕ)
    {e d₁ d₂ m₁ m₂ n₁ n₂ : Fin g → ℂ} (z : Fin g → ℂ) (hτ : τᵀ = τ) (hS : Sᵀ = S)
    (h_step_16026 : S *ᵥ (m₁ + τ *ᵥ m₂) = m₂ - aux_sym_8813 *ᵥ n₂)
    (h_step_7713 : aux_sym_8813ᵀ *ᵥ (m₁ + τ *ᵥ m₂) = n₁ + τ' *ᵥ n₂)
    (he : e = (1 / 2 : ℂ) • (τ *ᵥ d₁ + d₂)) :
    a * matrixComplexDef_106 S e d₁ (z + (m₁ + τ *ᵥ m₂)) +
        matrixComplexDef_32 a τ' n₂ (aux_sym_8813ᵀ *ᵥ (z + e)) =
      matrixComplexDef_32 a τ m₂ z + a * matrixComplexDef_106 S e d₁ z +
        Real.pi * I * a * (d₁ ⬝ᵥ m₁ - d₂ ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ + n₁ ⬝ᵥ n₂) := by
  set lam := m₁ + τ *ᵥ m₂ with aux_sym_6910
  set u := z + e with hu
  set M := aux_sym_8813ᵀ with hM
  have hQi : ∀ x y, x ⬝ᵥ aux_sym_8813 *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, hM, mulVec_transpose]
  have h_step_54115 : ∀ x y, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    intro x y
    rw [eq_of_matrix_lem_43, hS]
  have h2 : (z + lam + e) ⬝ᵥ S *ᵥ (z + lam + e) =
      u ⬝ᵥ S *ᵥ u + u ⬝ᵥ S *ᵥ lam + lam ⬝ᵥ S *ᵥ u + lam ⬝ᵥ S *ᵥ lam := by
    rw [show z + lam + e = u + lam by rw [hu]; abel]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have aux_sym_755 : lam ⬝ᵥ S *ᵥ u = u ⬝ᵥ S *ᵥ lam := h_step_54115 _ _
  have aux_sym_7858 : u ⬝ᵥ S *ᵥ lam = u ⬝ᵥ m₂ - (M *ᵥ u) ⬝ᵥ n₂ := by
    rw [h_step_16026, dotProduct_sub, hQi]
  have aux_sym_6595 : lam ⬝ᵥ S *ᵥ lam = lam ⬝ᵥ m₂ - (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ := by
    rw [h_step_16026, dotProduct_sub, hQi, h_step_7713]
  have aux_sym_8197 : lam ⬝ᵥ m₂ = m₁ ⬝ᵥ m₂ + (τ *ᵥ m₂) ⬝ᵥ m₂ := by
    rw [aux_sym_6910, add_dotProduct]
  have h_step_33036 : (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ = n₁ ⬝ᵥ n₂ + (τ' *ᵥ n₂) ⬝ᵥ n₂ := add_dotProduct _ _ _
  have aux_sym_8291 : (τ' *ᵥ n₂) ⬝ᵥ n₂ = n₂ ⬝ᵥ τ' *ᵥ n₂ := dotProduct_comm _ _
  have aux_sym_1340 : (τ *ᵥ m₂) ⬝ᵥ m₂ = m₂ ⬝ᵥ τ *ᵥ m₂ := dotProduct_comm _ _
  have h_step_52594 : (M *ᵥ u) ⬝ᵥ n₂ = n₂ ⬝ᵥ M *ᵥ u := dotProduct_comm _ _
  have h_step_28134 : d₁ ⬝ᵥ (z + lam) = d₁ ⬝ᵥ z + d₁ ⬝ᵥ m₁ + d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [aux_sym_6910, dotProduct_add, dotProduct_add]
    ring
  have aux_sym_10327 : u ⬝ᵥ m₂ = z ⬝ᵥ m₂ + e ⬝ᵥ m₂ := add_dotProduct _ _ _
  have h_step_51841 : m₂ ⬝ᵥ z = z ⬝ᵥ m₂ := dotProduct_comm _ _
  have h_step_19138 : e ⬝ᵥ m₂ = (1 / 2 : ℂ) * ((τ *ᵥ d₁) ⬝ᵥ m₂ + d₂ ⬝ᵥ m₂) := by
    rw [he, smul_dotProduct, add_dotProduct, smul_eq_mul]
  have h_step_46467 : (τ *ᵥ d₁) ⬝ᵥ m₂ = d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [dotProduct_comm, eq_of_matrix_lem_43, hτ]
  unfold matrixComplexDef_106 matrixComplexDef_32
  set c : ℂ := Real.pi * I * a with hc
  linear_combination (-c) * h2 + (-c) * aux_sym_755 + (-2 * c) * aux_sym_7858 + (-c) * aux_sym_6595 + (-c) * aux_sym_8197 + c * h_step_33036 +
    c * aux_sym_8291 + (-c) * aux_sym_1340 + (2 * c) * h_step_52594 + c * h_step_28134 + (-2 * c) * aux_sym_10327 + (2 * c) * h_step_51841 +
    (-2 * c) * h_step_19138 + (-c) * h_step_46467

theorem aux_lem_733 : matrixDetComplexDef_49 := by
  intro g γ hγ τ hτ
  obtain ⟨⟨h_step_20131, h_step_42906, h_step_40829⟩, ⟨hAB₀, h_step_9074, h_step_51177⟩⟩ := aux_lem_7625 hγ
  set A₀ := γ.toBlocks₁₁ with hA₀
  set B₀ := γ.toBlocks₁₂ with hB₀
  set C₀ := γ.toBlocks₂₁ with hC₀
  set D₀ := γ.toBlocks₂₂ with h_step_19176
  set A := A₀.map (Int.cast : ℤ → ℂ) with hA
  set B := B₀.map (Int.cast : ℤ → ℂ) with hB
  set C := C₀.map (Int.cast : ℤ → ℂ) with hC
  set D := D₀.map (Int.cast : ℤ → ℂ) with hD
  have hAC : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, aux_eq_lem_2662, transpose_map] using complex_eq_of_matrix_lem_59 h_step_20131
  have hBD : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, aux_eq_lem_2662, transpose_map] using complex_eq_of_matrix_lem_59 h_step_42906
  have hAD : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, aux_eq_lem_2662, transpose_map, Matrix.map_sub] using complex_eq_of_matrix_lem_59 h_step_40829
  have hCD : C * Dᵀ = D * Cᵀ := by
    simpa [C, D, aux_eq_lem_2662, transpose_map] using complex_eq_of_matrix_lem_59 h_step_9074
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have h_step_52148 : τᵀ = τ := hτ.1
  set Q := matrixComplexDef_19 γ τ with hQ
  have h_step_49587 : Q = C * τ + D := rfl
  have h_step_49029 : Qᵀ = τ * Cᵀ + Dᵀ := by rw [h_step_49587, transpose_add, transpose_mul, h_step_52148]
  have h_step_44540 : (matrixComplexDef_17 γ τ)ᵀ = τ * Aᵀ + Bᵀ := by
    rw [show matrixComplexDef_17 γ τ = A * τ + B from rfl, transpose_add, transpose_mul, h_step_52148]
  have aux_sym_6395 : IsUnit Q.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_matrix_complex_lem_4 hγ hτ)
  have h_step_20314 : Q⁻¹ * Q = 1 := nonsing_inv_mul Q aux_sym_6395
  have h_step_28330 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q aux_sym_6395
  set M := (Q⁻¹)ᵀ with hM
  have h_step_4686 : M * Qᵀ = 1 := by rw [hM, ← transpose_mul, h_step_28330, transpose_one]
  have h_step_10494 : Qᵀ * M = 1 := by rw [hM, ← transpose_mul, h_step_20314, transpose_one]
  set S := Q⁻¹ * C with hS
  have h_step_5702 : C * Qᵀ = Q * Cᵀ := by
    rw [h_step_49029, h_step_49587, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  have h_step_54115 : Sᵀ = S := by
    rw [hS, transpose_mul]
    calc Cᵀ * (Q⁻¹)ᵀ = Q⁻¹ * (Q * Cᵀ) * (Q⁻¹)ᵀ := by
          rw [← Matrix.mul_assoc Q⁻¹ Q, h_step_20314, Matrix.one_mul]
      _ = Q⁻¹ * (C * (Qᵀ * (Q⁻¹)ᵀ)) := by rw [← h_step_5702]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * C := by rw [← hM, h_step_10494, Matrix.mul_one]
  have hsym : Qᵀ * matrixComplexDef_17 γ τ = (matrixComplexDef_17 γ τ)ᵀ * Q := by
    have h := eq_of_matrix_complex_lem_241 hAC hBD hAD τ τ
    rw [sub_self, ← h_step_49029, ← h_step_44540, sub_eq_zero] at h
    exact h
  have h_step_33544 : Qᵀ * matrixComplexDef_22 γ τ = (matrixComplexDef_17 γ τ)ᵀ := by
    rw [show matrixComplexDef_22 γ τ = matrixComplexDef_17 γ τ * Q⁻¹ from rfl, ← Matrix.mul_assoc,
      hsym, Matrix.mul_assoc, h_step_28330, Matrix.mul_one]
  have hI₁ : Qᵀ * A - (matrixComplexDef_17 γ τ)ᵀ * C = 1 := by
    have e : (τ * Cᵀ + Dᵀ) * A - (τ * Aᵀ + Bᵀ) * C - 1 =
        τ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C - 1) := by noncomm_ring
    rw [hAC, hDA, sub_self, sub_self, Matrix.mul_zero, zero_add, ← h_step_49029, ← h_step_44540] at e
    exact sub_eq_zero.mp e
  have hI₂ : (matrixComplexDef_17 γ τ)ᵀ * D - Qᵀ * B = τ := by
    have e : (τ * Aᵀ + Bᵀ) * D - (τ * Cᵀ + Dᵀ) * B - τ =
        τ * (Aᵀ * D - Cᵀ * B - 1) + (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    rw [hAD, hBD, sub_self, sub_self, Matrix.mul_zero, add_zero, ← h_step_49029, ← h_step_44540] at e
    exact sub_eq_zero.mp e
  have h_step_6662 : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂) =
      complexDef_594 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        matrixComplexDef_22 γ τ *ᵥ complexDef_594 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
    intro m₁ m₂
    have key : Qᵀ *ᵥ (complexDef_594 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        matrixComplexDef_22 γ τ *ᵥ complexDef_594 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) =
        complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂ := by
      rw [mulVec_add, mulVec_mulVec, h_step_33544, aux_eq_lem_1150, aux_eq_lem_14636, aux_eq_lem_3316,
        eq_of_matrix_lem_430, eq_of_matrix_lem_430, eq_of_matrix_lem_430, eq_of_matrix_lem_430]
      calc _ = ((Qᵀ * A) *ᵥ complexDef_594 m₁ - ((matrixComplexDef_17 γ τ)ᵀ * C) *ᵥ complexDef_594 m₁) +
            (((matrixComplexDef_17 γ τ)ᵀ * D) *ᵥ complexDef_594 m₂ - (Qᵀ * B) *ᵥ complexDef_594 m₂) := by
            simp only [mulVec_add, mulVec_sub, mulVec_neg, mulVec_mulVec]
            abel
        _ = complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂ := by
            rw [← sub_mulVec, ← sub_mulVec, hI₁, hI₂, one_mulVec]
    rw [← key, mulVec_mulVec, h_step_4686, one_mulVec]
  have hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A₀ *ᵥ m₁ - B₀ *ᵥ m₂ = n₁ ∧ -(C₀ *ᵥ m₁) + D₀ *ᵥ m₂ = n₂ := by
    intro n₁ n₂
    have h_step_47407 : D₀ * A₀ᵀ - C₀ * B₀ᵀ = 1 := by
      simpa [transpose_sub, transpose_mul] using congrArg transpose h_step_51177
    refine ⟨D₀ᵀ *ᵥ n₁ + B₀ᵀ *ᵥ n₂, C₀ᵀ *ᵥ n₁ + A₀ᵀ *ᵥ n₂, ?_, ?_⟩
    · calc _ = (A₀ * D₀ᵀ - B₀ * C₀ᵀ) *ᵥ n₁ + (A₀ * B₀ᵀ - B₀ * A₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₁ := by rw [h_step_51177, hAB₀, sub_self, zero_mulVec, one_mulVec, add_zero]
    · calc _ = (D₀ * C₀ᵀ - C₀ * D₀ᵀ) *ᵥ n₁ + (D₀ * A₀ᵀ - C₀ * B₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₂ := by rw [h_step_9074, sub_self, zero_mulVec, h_step_47407, one_mulVec, zero_add]
  set d₁ : Fin g → ℤ := fun i => (A₀ᵀ * C₀) i i with hd₁
  set d₂ : Fin g → ℤ := fun i => (B₀ᵀ * D₀) i i with hd₂
  set e : Fin g → ℂ := (1 / 2 : ℂ) • (τ *ᵥ complexDef_594 d₁ + complexDef_594 d₂) with he
  set q := matrixComplexDef_106 S e (complexDef_594 d₁) with hq
  have aux_sym_4200 : ∀ (a : ℕ) (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂))) *
          exp (matrixComplexDef_32 a (matrixComplexDef_22 γ τ)
            (complexDef_594 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) (M *ᵥ z + M *ᵥ e)) =
        exp (matrixComplexDef_32 a τ (complexDef_594 m₂) z) * exp (a * q z) := by
    intro a m₁ m₂ z
    have h_step_8071 : C *ᵥ (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂) =
        Q *ᵥ complexDef_594 m₂ - complexDef_594 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [aux_eq_lem_14636, aux_eq_lem_3316, eq_of_matrix_lem_430, eq_of_matrix_lem_430, h_step_49587]
      simp only [mulVec_add, add_mulVec, ← mulVec_mulVec]
      abel
    have h_step_16026 : S *ᵥ (complexDef_594 m₁ + τ *ᵥ complexDef_594 m₂) =
        complexDef_594 m₂ - Q⁻¹ *ᵥ complexDef_594 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [hS, ← mulVec_mulVec, h_step_8071, mulVec_sub, mulVec_mulVec, h_step_20314, one_mulVec]
    have aux_sym_8526 := of_matrix_complex_lem_64 a z h_step_52148 h_step_54115 h_step_16026 (h_step_6662 m₁ m₂) he
    obtain ⟨k, hk⟩ := eq_of_matrix_lem_471 h_step_20131 h_step_42906 h_step_40829 m₁ m₂
    have h_step_48542 : complexDef_594 d₁ ⬝ᵥ complexDef_594 m₁ - complexDef_594 d₂ ⬝ᵥ complexDef_594 m₂ -
        complexDef_594 m₁ ⬝ᵥ complexDef_594 m₂ + complexDef_594 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) ⬝ᵥ
          complexDef_594 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) = 2 * (k : ℂ) := by
      simp only [complex_eq_lem_276]
      exact_mod_cast hk
    rw [h_step_48542, mulVec_add] at aux_sym_8526
    rw [← Complex.exp_add, ← Complex.exp_add, aux_sym_8526, Complex.exp_add _ (Real.pi * I * a * _),
      show (Real.pi * I * a * (2 * (k : ℂ)) : ℂ) = ((a * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinv : ∀ w, ∃ z, M *ᵥ z + M *ᵥ e = w := fun w =>
    ⟨Qᵀ *ᵥ w - e, by rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, h_step_4686, one_mulVec]⟩
  have h_step_8192 : Differentiable ℂ q := by
    rw [hq]
    unfold matrixComplexDef_106
    simp only [dotProduct, mulVec]
    fun_prop
  have aux_sym_8385 : ∀ X : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ (fun z : Fin g → ℂ => X *ᵥ z) :=
    fun X => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin X)).differentiable
  refine ⟨M, M *ᵥ e, q, ?_, fun a _ f => ?_⟩
  · rw [hM, det_transpose]
    exact isUnit_nonsing_inv_det Q aux_sym_6395
  rw [complex_deriv_iff_of_matrix_lem, complex_deriv_iff_of_matrix_lem,
    exp_iff_of_matrix_complex_lem A₀ B₀ C₀ D₀ h_step_6662 (aux_sym_4200 a) hsurj hinv f]
  refine and_congr_left' ⟨fun hf => ?_, fun hF => ?_⟩
  · exact ((h_step_8192.const_mul (a : ℂ)).cexp).mul (hf.comp ((aux_sym_8385 M).add_const _))
  · have hf : f = fun w => exp (-(a * q (Qᵀ *ᵥ w - e))) *
        (exp (a * q (Qᵀ *ᵥ w - e)) * f (M *ᵥ (Qᵀ *ᵥ w - e) + M *ᵥ e)) := by
      funext w
      rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, h_step_4686, one_mulVec, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hf]
    have hz : Differentiable ℂ (fun w : Fin g → ℂ => Qᵀ *ᵥ w - e) := (aux_sym_8385 _).sub_const _
    exact ((h_step_8192.comp hz).const_mul (a : ℂ)).neg.cexp.mul (hF.comp hz)

end aux_sym_5167.aux_sym_6953
