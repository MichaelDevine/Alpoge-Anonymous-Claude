module
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem matrix_linear_eq_of_matrix_lem_678 (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    matrixDef_858 (X *ᵥ v) = X.map (Int.cast : ℤ → ℂ) *ᵥ matrixDef_858 v := by
  ext i
  simp [matrixDef_858, mulVec, dotProduct]

private theorem core_arithmetic_eq_lem_22706 (u v : Fin g → ℤ) :
    matrixDef_858 (u + v) = matrixDef_858 u + matrixDef_858 v := by
  ext i
  simp [matrixDef_858]

private theorem matrix_linear_eq_lem_932 (u v : Fin g → ℤ) :
    matrixDef_858 (u - v) = matrixDef_858 u - matrixDef_858 v := by
  ext i
  simp [matrixDef_858]

private theorem matrix_linear_eq_lem_2654 (u : Fin g → ℤ) : matrixDef_858 (-u) = -matrixDef_858 u := by
  ext i
  simp [matrixDef_858]

private theorem matrix_linear_eq_lem_4762 (u v : Fin g → ℤ) :
    matrixDef_858 u ⬝ᵥ matrixDef_858 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [matrixDef_858, dotProduct]

private theorem matrix_linear_eq_of_matrix_lem_248 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map (Int.cast : ℤ → ℂ) * Y.map (Int.cast : ℤ → ℂ) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private theorem matrix_linear_eq_of_matrix_lem_830 {X Y : Matrix (Fin g) (Fin g) ℤ} (h : X = Y) :
    X.map (Int.cast : ℤ → ℂ) = Y.map (Int.cast : ℤ → ℂ) := by
  rw [h]

private theorem matrix_linear_eq_of_matrix_lem_502 {R : Type*} [CommRing R]
    (A C : Matrix (Fin g) (Fin g) R) (x y : Fin g → R) :
    (A *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ (Aᵀ * C) *ᵥ y := by
  rw [dotProduct_mulVec x, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec]

private theorem matrix_linear_eq_lem_3178 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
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

private theorem matrix_linear_eq_of_matrix_lem_1102 {A B C D : Matrix (Fin g) (Fin g) ℂ}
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

private theorem matrix_linear_eq_of_matrix_lem_1366 (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    (star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ Y *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ Y *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem matrix_linear_ne_zero_of_matrix_lem_8 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {v : Fin g → ℂ} (core_arithmetic_eq_lem_15176 : v ≠ 0) : star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v ≠ 0 := by
  intro h
  have core_arithmetic_eq_of_has_deriv_lem_2 := matrix_linear_eq_of_matrix_lem_1366 Y v
  rw [h, Complex.zero_re] at core_arithmetic_eq_of_has_deriv_lem_2
  have hx := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hy := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at hx hy
  by_cases hxz : (fun i => (v i).re) = 0
  · have hyz : (fun i => (v i).im) ≠ 0 := by
      intro hyz
      apply core_arithmetic_eq_lem_15176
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

private theorem matrix_linear_eq_of_matrix_lem_600 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map Complex.im).map (fun t : ℝ => (t : ℂ)) := by
  ext i j
  have hij : τ j i = τ i j := by
    simpa using congrFun (congrFun hτ i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  apply Complex.ext <;> simp; ring

private theorem matrix_linear_eq_of_matrix_lem_840 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem det_ne_zero_of_matrix_lem_44 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    (matrixMatrixDef_46 γ τ).det ≠ 0 := by
  obtain ⟨⟨hAC, hBD, hAD⟩, -⟩ := matrix_linear_eq_lem_3178 hγ
  intro h
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_7032⟩ := exists_mulVec_eq_zero_iff.mpr h
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have h_step_hyp_3852 : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, matrix_linear_eq_of_matrix_lem_248, transpose_map] using matrix_linear_eq_of_matrix_lem_830 hAC
  have h_step_hyp_7070 : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, matrix_linear_eq_of_matrix_lem_248, transpose_map] using matrix_linear_eq_of_matrix_lem_830 hBD
  have h_step_hyp_60850 : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, matrix_linear_eq_of_matrix_lem_248, transpose_map, Matrix.map_sub] using matrix_linear_eq_of_matrix_lem_830 hAD
  have hQ : matrixMatrixDef_46 γ τ = C * τ + D := rfl
  have h_eq_hyp_4530 : (C * τ + D)ᴴ = τᴴ * Cᵀ + Dᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, matrix_linear_eq_of_matrix_lem_840, matrix_linear_eq_of_matrix_lem_840]
  have h_step_hyp_35220 : (A * τ + B)ᴴ = τᴴ * Aᵀ + Bᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, matrix_linear_eq_of_matrix_lem_840, matrix_linear_eq_of_matrix_lem_840]
  have key := matrix_linear_eq_of_matrix_lem_1102 h_step_hyp_3852 h_step_hyp_7070 h_step_hyp_60850 τᴴ τ
  rw [← h_eq_hyp_4530, ← h_step_hyp_35220] at key
  rw [hQ] at h_eq_hyp_7032
  have h0 : star v ⬝ᵥ (τ - τᴴ) *ᵥ v = 0 := by
    rw [← key, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h_eq_hyp_7032, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, h_eq_hyp_7032, star_zero, zero_dotProduct]
  rw [matrix_linear_eq_of_matrix_lem_600 hτ.1, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  have h_card_ne_zero_hyp_2 : (2 * I : ℂ) ≠ 0 := by simp
  exact matrix_linear_ne_zero_of_matrix_lem_8 hτ.2 core_arithmetic_eq_lem_15176 ((mul_eq_zero.mp h0).resolve_left h_card_ne_zero_hyp_2)

private def matrixMatrixDef_72 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * a * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * a * (v ⬝ᵥ z)

private def IsDiffMatrixMatrixIffPred (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂)) =
      exp (matrixMatrixDef_72 a τ (matrixDef_858 m₂) z) * f z

private theorem diff_iff_of_matrix_lem (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) : IsDiffSubmoduleMatrixEqPred a τ f ↔ Differentiable ℂ f ∧ IsDiffMatrixMatrixIffPred a τ f := by
  have h0 : matrixDef_858 (0 : Fin g → ℤ) = 0 := by
    ext i
    simp [matrixDef_858]
  refine ⟨fun ⟨hd, hf⟩ => ⟨hd, fun m₁ m₂ z => ?_⟩, fun ⟨hd, hf⟩ => ⟨hd, fun m z => ⟨?_, ?_⟩⟩⟩
  · rw [show z + (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂) = z + τ *ᵥ matrixDef_858 m₂ + matrixDef_858 m₁ by
      abel, (hf m₁ _).1, (hf m₂ z).2]
    rfl
  · simpa [h0, matrixMatrixDef_72] using hf m 0 z
  · simpa [h0, matrixMatrixDef_72] using hf 0 m z

private theorem matrix_linear_prop_of_matrix_lem_122 {a : ℕ} {τ τ' M : Matrix (Fin g) (Fin g) ℂ}
    {ε : Fin g → ℂ} {q : (Fin g → ℂ) → ℂ} (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hM : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂) =
      matrixDef_858 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ matrixDef_858 (-(C *ᵥ m₁) + D *ᵥ m₂))
    (matrix_linear_eq_lem_5150 : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂))) *
          exp (matrixMatrixDef_72 a τ' (matrixDef_858 (-(C *ᵥ m₁) + D *ᵥ m₂)) (M *ᵥ z + ε)) =
        exp (matrixMatrixDef_72 a τ (matrixDef_858 m₂) z) * exp (a * q z))
    (hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A *ᵥ m₁ - B *ᵥ m₂ = n₁ ∧ -(C *ᵥ m₁) + D *ᵥ m₂ = n₂)
    (hinv : ∀ w, ∃ z, M *ᵥ z + ε = w) (f : (Fin g → ℂ) → ℂ) :
    IsDiffMatrixMatrixIffPred a τ' f ↔ IsDiffMatrixMatrixIffPred a τ (fun z => exp (a * q z) * f (M *ᵥ z + ε)) := by
  have hshift : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      M *ᵥ (z + (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂)) + ε = M *ᵥ z + ε +
        (matrixDef_858 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ matrixDef_858 (-(C *ᵥ m₁) + D *ᵥ m₂)) := by
    intro m₁ m₂ z
    rw [mulVec_add, hM]
    abel
  constructor
  · intro hf m₁ m₂ z
    simp only
    rw [hshift, hf, ← mul_assoc, matrix_linear_eq_lem_5150, mul_assoc]
  · intro hF n₁ n₂ w
    obtain ⟨m₁, m₂, rfl, rfl⟩ := hsurj n₁ n₂
    obtain ⟨z, rfl⟩ := hinv w
    have h := hF m₁ m₂ z
    simp only at h
    rw [hshift, ← mul_assoc, ← matrix_linear_eq_lem_5150, mul_assoc] at h
    exact mul_left_cancel₀ (exp_ne_zero _) h

private theorem core_arithmetic_eq_of_matrix_lem_36 {R : Type*} [CommRing R] (X : Matrix (Fin g) (Fin g) R)
    (x y : Fin g → R) : x ⬝ᵥ X *ᵥ y = y ⬝ᵥ Xᵀ *ᵥ x := by
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

private theorem matrix_linear_eq_of_matrix_lem_650 {X : Matrix (Fin g) (Fin g) ℤ} (hX : Xᵀ = X)
    (m : Fin g → ℤ) : ∃ k : ℤ, m ⬝ᵥ X *ᵥ m - (fun i => X i i) ⬝ᵥ m = 2 * k := by
  set U : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if i < j then X i j else 0
  have hsymm : ∀ i j, X j i = X i j := fun i j => by
    simpa using congrFun (congrFun hX i) j
  have h_step_hyp_17550 : X = U + Uᵀ + diagonal (fun i => X i i) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [U, h, not_lt_of_gt h, h.ne]
    · simp [U]
    · simp [U, h, not_lt_of_gt h, h.ne', hsymm]
  have hUT : m ⬝ᵥ Uᵀ *ᵥ m = m ⬝ᵥ U *ᵥ m := by
    rw [core_arithmetic_eq_of_matrix_lem_36, transpose_transpose]
  have hXm : m ⬝ᵥ X *ᵥ m = 2 * (m ⬝ᵥ U *ᵥ m) + m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m := by
    conv_lhs => rw [h_step_hyp_17550]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hUT]
    ring
  have h_step_hyp_18170 : ∀ i, ∃ r : ℤ, m i * (m i - 1) = r + r := fun i => Int.even_mul_pred_self (m i)
  choose r hr using h_step_hyp_18170
  have hd : m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m - (fun i => X i i) ⬝ᵥ m =
      2 * ∑ i, X i i * r i := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination X i i * hr i
  exact ⟨m ⬝ᵥ U *ᵥ m + ∑ i, X i i * r i, by rw [hXm]; linear_combination hd⟩

private theorem matrix_linear_eq_of_matrix_lem_732 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (m₁ m₂ : Fin g → ℤ) : ∃ k : ℤ,
      (fun i => (Aᵀ * C) i i) ⬝ᵥ m₁ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ +
        (A *ᵥ m₁ - B *ᵥ m₂) ⬝ᵥ (-(C *ᵥ m₁) + D *ᵥ m₂) = 2 * k := by
  obtain ⟨k₁, hk₁⟩ := matrix_linear_eq_of_matrix_lem_650 (X := Aᵀ * C)
    (by rw [transpose_mul, transpose_transpose, hAC]) m₁
  obtain ⟨k₂, hk₂⟩ := matrix_linear_eq_of_matrix_lem_650 (X := Bᵀ * D)
    (by rw [transpose_mul, transpose_transpose, hBD]) m₂
  have hswap : m₂ ⬝ᵥ (Bᵀ * C) *ᵥ m₁ = m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [core_arithmetic_eq_of_matrix_lem_36, transpose_mul, transpose_transpose]
  have h_step_hyp_45698 : m₁ ⬝ᵥ (Aᵀ * D) *ᵥ m₂ = m₁ ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [show Aᵀ * D = 1 + Cᵀ * B by rw [← hAD]; abel, add_mulVec, one_mulVec, dotProduct_add]
  refine ⟨-k₁ - k₂ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂, ?_⟩
  simp only [sub_dotProduct, dotProduct_add, dotProduct_neg, matrix_linear_eq_of_matrix_lem_502]
  linear_combination -hk₁ + h_step_hyp_45698 + hswap - hk₂

private def matrixMatrixDef_164 (S : Matrix (Fin g) (Fin g) ℂ) (e d z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * ((z + e) ⬝ᵥ S *ᵥ (z + e))) + Real.pi * I * (d ⬝ᵥ z)

private theorem matrix_linear_eq_of_matrix_lem_722 {τ τ' S idealDef_250 : Matrix (Fin g) (Fin g) ℂ} (a : ℕ)
    {e d₁ d₂ m₁ m₂ n₁ n₂ : Fin g → ℂ} (z : Fin g → ℂ) (hτ : τᵀ = τ) (hS : Sᵀ = S)
    (h_step_hyp_18126 : S *ᵥ (m₁ + τ *ᵥ m₂) = m₂ - idealDef_250 *ᵥ n₂)
    (h_step_hyp_8770 : idealDef_250ᵀ *ᵥ (m₁ + τ *ᵥ m₂) = n₁ + τ' *ᵥ n₂)
    (he : e = (1 / 2 : ℂ) • (τ *ᵥ d₁ + d₂)) :
    a * matrixMatrixDef_164 S e d₁ (z + (m₁ + τ *ᵥ m₂)) +
        matrixMatrixDef_72 a τ' n₂ (idealDef_250ᵀ *ᵥ (z + e)) =
      matrixMatrixDef_72 a τ m₂ z + a * matrixMatrixDef_164 S e d₁ z +
        Real.pi * I * a * (d₁ ⬝ᵥ m₁ - d₂ ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ + n₁ ⬝ᵥ n₂) := by
  set lam := m₁ + τ *ᵥ m₂ with val_fld_4140
  set u := z + e with hu
  set M := idealDef_250ᵀ with hM
  have hQi : ∀ x y, x ⬝ᵥ idealDef_250 *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, hM, mulVec_transpose]
  have h_mem_hyp_4196 : ∀ x y, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    intro x y
    rw [core_arithmetic_eq_of_matrix_lem_36, hS]
  have h2 : (z + lam + e) ⬝ᵥ S *ᵥ (z + lam + e) =
      u ⬝ᵥ S *ᵥ u + u ⬝ᵥ S *ᵥ lam + lam ⬝ᵥ S *ᵥ u + lam ⬝ᵥ S *ᵥ lam := by
    rw [show z + lam + e = u + lam by rw [hu]; abel]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have matrix_linear_eq_lem_662 : lam ⬝ᵥ S *ᵥ u = u ⬝ᵥ S *ᵥ lam := h_mem_hyp_4196 _ _
  have matrix_linear_eq_lem_9940 : u ⬝ᵥ S *ᵥ lam = u ⬝ᵥ m₂ - (M *ᵥ u) ⬝ᵥ n₂ := by
    rw [h_step_hyp_18126, dotProduct_sub, hQi]
  have matrix_linear_eq_lem_8308 : lam ⬝ᵥ S *ᵥ lam = lam ⬝ᵥ m₂ - (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ := by
    rw [h_step_hyp_18126, dotProduct_sub, hQi, h_step_hyp_8770]
  have core_arithmetic_eq_lem_18972 : lam ⬝ᵥ m₂ = m₁ ⬝ᵥ m₂ + (τ *ᵥ m₂) ⬝ᵥ m₂ := by
    rw [val_fld_4140, add_dotProduct]
  have h_eq_hyp_5750 : (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ = n₁ ⬝ᵥ n₂ + (τ' *ᵥ n₂) ⬝ᵥ n₂ := add_dotProduct _ _ _
  have witt_subspace_eq_lem_2668 : (τ' *ᵥ n₂) ⬝ᵥ n₂ = n₂ ⬝ᵥ τ' *ᵥ n₂ := dotProduct_comm _ _
  have core_arithmetic_eq_lem_2660 : (τ *ᵥ m₂) ⬝ᵥ m₂ = m₂ ⬝ᵥ τ *ᵥ m₂ := dotProduct_comm _ _
  have h_eq_hyp_9178 : (M *ᵥ u) ⬝ᵥ n₂ = n₂ ⬝ᵥ M *ᵥ u := dotProduct_comm _ _
  have h_step_hyp_31906 : d₁ ⬝ᵥ (z + lam) = d₁ ⬝ᵥ z + d₁ ⬝ᵥ m₁ + d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [val_fld_4140, dotProduct_add, dotProduct_add]
    ring
  have artin_galois_ne_zero_lem_828 : u ⬝ᵥ m₂ = z ⬝ᵥ m₂ + e ⬝ᵥ m₂ := add_dotProduct _ _ _
  have h_step_hyp_58570 : m₂ ⬝ᵥ z = z ⬝ᵥ m₂ := dotProduct_comm _ _
  have h_eq_hyp_3380 : e ⬝ᵥ m₂ = (1 / 2 : ℂ) * ((τ *ᵥ d₁) ⬝ᵥ m₂ + d₂ ⬝ᵥ m₂) := by
    rw [he, smul_dotProduct, add_dotProduct, smul_eq_mul]
  have h_eq_hyp_8098 : (τ *ᵥ d₁) ⬝ᵥ m₂ = d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [dotProduct_comm, core_arithmetic_eq_of_matrix_lem_36, hτ]
  unfold matrixMatrixDef_164 matrixMatrixDef_72
  set c : ℂ := Real.pi * I * a with hc
  linear_combination (-c) * h2 + (-c) * matrix_linear_eq_lem_662 + (-2 * c) * matrix_linear_eq_lem_9940 + (-c) * matrix_linear_eq_lem_8308 + (-c) * core_arithmetic_eq_lem_18972 + c * h_eq_hyp_5750 +
    c * witt_subspace_eq_lem_2668 + (-c) * core_arithmetic_eq_lem_2660 + (2 * c) * h_eq_hyp_9178 + c * h_step_hyp_31906 + (-2 * c) * artin_galois_ne_zero_lem_828 + (2 * c) * h_step_hyp_58570 +
    (-2 * c) * h_eq_hyp_3380 + (-c) * h_eq_hyp_8098

theorem matrix_linear_eq_lem_292 : IsMatrixDetIffPred4 := by
  intro g γ hγ τ hτ
  obtain ⟨⟨h_step_hyp_22756, h_step_hyp_48478, h_step_hyp_46236⟩, ⟨hAB₀, h_step_hyp_10314, h_step_hyp_57828⟩⟩ := matrix_linear_eq_lem_3178 hγ
  set A₀ := γ.toBlocks₁₁ with hA₀
  set B₀ := γ.toBlocks₁₂ with hB₀
  set C₀ := γ.toBlocks₂₁ with hC₀
  set D₀ := γ.toBlocks₂₂ with h_eq_hyp_3386
  set A := A₀.map (Int.cast : ℤ → ℂ) with hA
  set B := B₀.map (Int.cast : ℤ → ℂ) with hB
  set C := C₀.map (Int.cast : ℤ → ℂ) with hC
  set D := D₀.map (Int.cast : ℤ → ℂ) with hD
  have hAC : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, matrix_linear_eq_of_matrix_lem_248, transpose_map] using matrix_linear_eq_of_matrix_lem_830 h_step_hyp_22756
  have hBD : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, matrix_linear_eq_of_matrix_lem_248, transpose_map] using matrix_linear_eq_of_matrix_lem_830 h_step_hyp_48478
  have hAD : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, matrix_linear_eq_of_matrix_lem_248, transpose_map, Matrix.map_sub] using matrix_linear_eq_of_matrix_lem_830 h_step_hyp_46236
  have hCD : C * Dᵀ = D * Cᵀ := by
    simpa [C, D, matrix_linear_eq_of_matrix_lem_248, transpose_map] using matrix_linear_eq_of_matrix_lem_830 h_step_hyp_10314
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have h_mem_hyp_4058 : τᵀ = τ := hτ.1
  set Q := matrixMatrixDef_46 γ τ with hQ
  have h_step_hyp_55996 : Q = C * τ + D := rfl
  have h_step_hyp_55370 : Qᵀ = τ * Cᵀ + Dᵀ := by rw [h_step_hyp_55996, transpose_add, transpose_mul, h_mem_hyp_4058]
  have h_step_hyp_50318 : (matrixMatrixDef_42 γ τ)ᵀ = τ * Aᵀ + Bᵀ := by
    rw [show matrixMatrixDef_42 γ τ = A * τ + B from rfl, transpose_add, transpose_mul, h_mem_hyp_4058]
  have diff_det_eq_of_matrix_lem_6 : IsUnit Q.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_matrix_lem_44 hγ hτ)
  have h_step_hyp_22938 : Q⁻¹ * Q = 1 := nonsing_inv_mul Q diff_det_eq_of_matrix_lem_6
  have h_step_hyp_32124 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q diff_det_eq_of_matrix_lem_6
  set M := (Q⁻¹)ᵀ with hM
  have h_step_hyp_5328 : M * Qᵀ = 1 := by rw [hM, ← transpose_mul, h_step_hyp_32124, transpose_one]
  have h_le_hyp_2852 : Qᵀ * M = 1 := by rw [hM, ← transpose_mul, h_step_hyp_22938, transpose_one]
  set S := Q⁻¹ * C with hS
  have h_det_ne_zero_hyp_2 : C * Qᵀ = Q * Cᵀ := by
    rw [h_step_hyp_55370, h_step_hyp_55996, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  have h_mem_hyp_4196 : Sᵀ = S := by
    rw [hS, transpose_mul]
    calc Cᵀ * (Q⁻¹)ᵀ = Q⁻¹ * (Q * Cᵀ) * (Q⁻¹)ᵀ := by
          rw [← Matrix.mul_assoc Q⁻¹ Q, h_step_hyp_22938, Matrix.one_mul]
      _ = Q⁻¹ * (C * (Qᵀ * (Q⁻¹)ᵀ)) := by rw [← h_det_ne_zero_hyp_2]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * C := by rw [← hM, h_le_hyp_2852, Matrix.mul_one]
  have hsym : Qᵀ * matrixMatrixDef_42 γ τ = (matrixMatrixDef_42 γ τ)ᵀ * Q := by
    have h := matrix_linear_eq_of_matrix_lem_1102 hAC hBD hAD τ τ
    rw [sub_self, ← h_step_hyp_55370, ← h_step_hyp_50318, sub_eq_zero] at h
    exact h
  have h_step_hyp_37986 : Qᵀ * matrixMatrixDef_50 γ τ = (matrixMatrixDef_42 γ τ)ᵀ := by
    rw [show matrixMatrixDef_50 γ τ = matrixMatrixDef_42 γ τ * Q⁻¹ from rfl, ← Matrix.mul_assoc,
      hsym, Matrix.mul_assoc, h_step_hyp_32124, Matrix.mul_one]
  have hI₁ : Qᵀ * A - (matrixMatrixDef_42 γ τ)ᵀ * C = 1 := by
    have e : (τ * Cᵀ + Dᵀ) * A - (τ * Aᵀ + Bᵀ) * C - 1 =
        τ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C - 1) := by noncomm_ring
    rw [hAC, hDA, sub_self, sub_self, Matrix.mul_zero, zero_add, ← h_step_hyp_55370, ← h_step_hyp_50318] at e
    exact sub_eq_zero.mp e
  have hI₂ : (matrixMatrixDef_42 γ τ)ᵀ * D - Qᵀ * B = τ := by
    have e : (τ * Aᵀ + Bᵀ) * D - (τ * Cᵀ + Dᵀ) * B - τ =
        τ * (Aᵀ * D - Cᵀ * B - 1) + (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    rw [hAD, hBD, sub_self, sub_self, Matrix.mul_zero, add_zero, ← h_step_hyp_55370, ← h_step_hyp_50318] at e
    exact sub_eq_zero.mp e
  have h_step_hyp_7594 : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂) =
      matrixDef_858 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        matrixMatrixDef_50 γ τ *ᵥ matrixDef_858 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
    intro m₁ m₂
    have key : Qᵀ *ᵥ (matrixDef_858 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        matrixMatrixDef_50 γ τ *ᵥ matrixDef_858 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) =
        matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂ := by
      rw [mulVec_add, mulVec_mulVec, h_step_hyp_37986, matrix_linear_eq_lem_932, core_arithmetic_eq_lem_22706, matrix_linear_eq_lem_2654,
        matrix_linear_eq_of_matrix_lem_678, matrix_linear_eq_of_matrix_lem_678, matrix_linear_eq_of_matrix_lem_678, matrix_linear_eq_of_matrix_lem_678]
      calc _ = ((Qᵀ * A) *ᵥ matrixDef_858 m₁ - ((matrixMatrixDef_42 γ τ)ᵀ * C) *ᵥ matrixDef_858 m₁) +
            (((matrixMatrixDef_42 γ τ)ᵀ * D) *ᵥ matrixDef_858 m₂ - (Qᵀ * B) *ᵥ matrixDef_858 m₂) := by
            simp only [mulVec_add, mulVec_sub, mulVec_neg, mulVec_mulVec]
            abel
        _ = matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂ := by
            rw [← sub_mulVec, ← sub_mulVec, hI₁, hI₂, one_mulVec]
    rw [← key, mulVec_mulVec, h_step_hyp_5328, one_mulVec]
  have hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A₀ *ᵥ m₁ - B₀ *ᵥ m₂ = n₁ ∧ -(C₀ *ᵥ m₁) + D₀ *ᵥ m₂ = n₂ := by
    intro n₁ n₂
    have h_step_hyp_53558 : D₀ * A₀ᵀ - C₀ * B₀ᵀ = 1 := by
      simpa [transpose_sub, transpose_mul] using congrArg transpose h_step_hyp_57828
    refine ⟨D₀ᵀ *ᵥ n₁ + B₀ᵀ *ᵥ n₂, C₀ᵀ *ᵥ n₁ + A₀ᵀ *ᵥ n₂, ?_, ?_⟩
    · calc _ = (A₀ * D₀ᵀ - B₀ * C₀ᵀ) *ᵥ n₁ + (A₀ * B₀ᵀ - B₀ * A₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₁ := by rw [h_step_hyp_57828, hAB₀, sub_self, zero_mulVec, one_mulVec, add_zero]
    · calc _ = (D₀ * C₀ᵀ - C₀ * D₀ᵀ) *ᵥ n₁ + (D₀ * A₀ᵀ - C₀ * B₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₂ := by rw [h_step_hyp_10314, sub_self, zero_mulVec, h_step_hyp_53558, one_mulVec, zero_add]
  set d₁ : Fin g → ℤ := fun i => (A₀ᵀ * C₀) i i with hd₁
  set d₂ : Fin g → ℤ := fun i => (B₀ᵀ * D₀) i i with hd₂
  set e : Fin g → ℂ := (1 / 2 : ℂ) • (τ *ᵥ matrixDef_858 d₁ + matrixDef_858 d₂) with he
  set q := matrixMatrixDef_164 S e (matrixDef_858 d₁) with hq
  have matrix_linear_eq_lem_5150 : ∀ (a : ℕ) (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂))) *
          exp (matrixMatrixDef_72 a (matrixMatrixDef_50 γ τ)
            (matrixDef_858 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) (M *ᵥ z + M *ᵥ e)) =
        exp (matrixMatrixDef_72 a τ (matrixDef_858 m₂) z) * exp (a * q z) := by
    intro a m₁ m₂ z
    have h_step_hyp_9172 : C *ᵥ (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂) =
        Q *ᵥ matrixDef_858 m₂ - matrixDef_858 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [core_arithmetic_eq_lem_22706, matrix_linear_eq_lem_2654, matrix_linear_eq_of_matrix_lem_678, matrix_linear_eq_of_matrix_lem_678, h_step_hyp_55996]
      simp only [mulVec_add, add_mulVec, ← mulVec_mulVec]
      abel
    have h_step_hyp_18126 : S *ᵥ (matrixDef_858 m₁ + τ *ᵥ matrixDef_858 m₂) =
        matrixDef_858 m₂ - Q⁻¹ *ᵥ matrixDef_858 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [hS, ← mulVec_mulVec, h_step_hyp_9172, mulVec_sub, mulVec_mulVec, h_step_hyp_22938, one_mulVec]
    have coreArithmeticDef_2274 := matrix_linear_eq_of_matrix_lem_722 a z h_mem_hyp_4058 h_mem_hyp_4196 h_step_hyp_18126 (h_step_hyp_7594 m₁ m₂) he
    obtain ⟨k, hk⟩ := matrix_linear_eq_of_matrix_lem_732 h_step_hyp_22756 h_step_hyp_48478 h_step_hyp_46236 m₁ m₂
    have h_cont_hyp_248 : matrixDef_858 d₁ ⬝ᵥ matrixDef_858 m₁ - matrixDef_858 d₂ ⬝ᵥ matrixDef_858 m₂ -
        matrixDef_858 m₁ ⬝ᵥ matrixDef_858 m₂ + matrixDef_858 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) ⬝ᵥ
          matrixDef_858 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) = 2 * (k : ℂ) := by
      simp only [matrix_linear_eq_lem_4762]
      exact_mod_cast hk
    rw [h_cont_hyp_248, mulVec_add] at coreArithmeticDef_2274
    rw [← Complex.exp_add, ← Complex.exp_add, coreArithmeticDef_2274, Complex.exp_add _ (Real.pi * I * a * _),
      show (Real.pi * I * a * (2 * (k : ℂ)) : ℂ) = ((a * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinv : ∀ w, ∃ z, M *ᵥ z + M *ᵥ e = w := fun w =>
    ⟨Qᵀ *ᵥ w - e, by rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, h_step_hyp_5328, one_mulVec]⟩
  have h_step_hyp_9328 : Differentiable ℂ q := by
    rw [hq]
    unfold matrixMatrixDef_164
    simp only [dotProduct, mulVec]
    fun_prop
  have matrixLinearDef_1242 : ∀ X : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ (fun z : Fin g → ℂ => X *ᵥ z) :=
    fun X => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin X)).differentiable
  refine ⟨M, M *ᵥ e, q, ?_, fun a _ f => ?_⟩
  · rw [hM, det_transpose]
    exact isUnit_nonsing_inv_det Q diff_det_eq_of_matrix_lem_6
  rw [diff_iff_of_matrix_lem, diff_iff_of_matrix_lem,
    matrix_linear_prop_of_matrix_lem_122 A₀ B₀ C₀ D₀ h_step_hyp_7594 (matrix_linear_eq_lem_5150 a) hsurj hinv f]
  refine and_congr_left' ⟨fun hf => ?_, fun hF => ?_⟩
  · exact ((h_step_hyp_9328.const_mul (a : ℂ)).cexp).mul (hf.comp ((matrixLinearDef_1242 M).add_const _))
  · have hf : f = fun w => exp (-(a * q (Qᵀ *ᵥ w - e))) *
        (exp (a * q (Qᵀ *ᵥ w - e)) * f (M *ᵥ (Qᵀ *ᵥ w - e) + M *ᵥ e)) := by
      funext w
      rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, h_step_hyp_5328, one_mulVec, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hf]
    have hz : Differentiable ℂ (fun w : Fin g → ℂ => Qᵀ *ᵥ w - e) := (matrixLinearDef_1242 _).sub_const _
    exact ((h_step_hyp_9328.comp hz).const_mul (a : ℂ)).neg.cexp.mul (hF.comp hz)

end Arithmetic2.AbelianHeights
