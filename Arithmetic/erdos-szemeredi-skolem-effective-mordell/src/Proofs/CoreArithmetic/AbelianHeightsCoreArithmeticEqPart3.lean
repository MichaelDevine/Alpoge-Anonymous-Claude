module
public import Proofs.PolynomialRings.CoreArithmeticNs3868PolynomialRingsExists
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart46
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart14
import Proofs.TorusFourier.AbelianHeightsTorus2
import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma core_arithmetic_eq_of_matrix_lem_734 (Z : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
    (Z *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Zᵀ *ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma core_arithmetic_eq_of_matrix_lem_682 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {t : ℤ} (ht : t ≠ 0) {α β κ δ : Matrix (Fin g) (Fin g) ℤ}
    (hA : γ.toBlocks₁₁ = 1 + (2 * t) • α) (hB : γ.toBlocks₁₂ = (2 * t) • β)
    (hC : γ.toBlocks₂₁ = (2 * t) • κ) (hD : γ.toBlocks₂₂ = 1 + (2 * t) • δ) :
    βᵀ = β + (2 : ℤ) • (t • (β * αᵀ - α * βᵀ)) ∧ κᵀ = κ + (2 : ℤ) • (t • (κ * δᵀ - δ * κᵀ)) ∧
      δᵀ = α + (2 : ℤ) • (-α - t • (α * δᵀ - β * κᵀ)) := by
  obtain ⟨-, -, -, hAB, hCD, hAD⟩ :=
    matrix_linear_eq_of_matrix_lem_616 (core_arithmetic_mem_of_matrix_lem_42 hγ)
  rw [hA, hB] at hAB
  rw [hC, hD] at hCD
  rw [hA, hB, hC, hD] at hAD
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hAB hCD hAD
  have h2t : (2 * t : ℤ) ≠ 0 := by positivity
  refine ⟨smul_right_injective _ h2t ?_, smul_right_injective _ h2t ?_,
    smul_right_injective _ h2t ?_⟩
  · linear_combination (norm := module) hAB
  · linear_combination (norm := module) -hCD
  · linear_combination (norm := module) hAD

private def matrixMatrixDef_108 (α β κ δ : Matrix (Fin g) (Fin g) ℤ) (N M : ℤ) (a b : Fin g → ℤ) : ℤ :=
  (N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ b - a ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)) +
    M * ((N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)))

private lemma core_arithmetic_dvd_of_matrix_lem_10 {α β κ δ X₁ X₂ X₃ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : βᵀ = β + (2 : ℤ) • X₁) (h₂ : κᵀ = κ + (2 : ℤ) • X₂) (h₃ : δᵀ = α + (2 : ℤ) • X₃) (N t : ℤ)
    (a b u v : Fin g → ℤ) :
    2 * (N * (2 * t)) ∣ matrixMatrixDef_108 α β κ δ N (N * (2 * t)) (a + (2 * t) • u) (b + (2 * t) • v) -
      matrixMatrixDef_108 α β κ δ N (N * (2 * t)) a b := by
  have CoreArithmeticNs3954 : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [core_arithmetic_eq_of_matrix_lem_734, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [core_arithmetic_eq_of_matrix_lem_734, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have ArtinGaloisNs2546 : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
  have ArtinGaloisNs678 : (κ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ κ *ᵥ v + 2 * (b ⬝ᵥ X₂ *ᵥ v) := by
    rw [core_arithmetic_eq_of_matrix_lem_734, h₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have CoreArithmeticNs2394 : a ⬝ᵥ β *ᵥ u = u ⬝ᵥ β *ᵥ a + 2 * (u ⬝ᵥ X₁ *ᵥ a) := by
    rw [dotProduct_comm, core_arithmetic_eq_of_matrix_lem_734, h₁, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  refine ⟨(u ⬝ᵥ X₃ *ᵥ b + a ⬝ᵥ X₃ *ᵥ v - b ⬝ᵥ κ *ᵥ v - b ⬝ᵥ X₂ *ᵥ v + u ⬝ᵥ β *ᵥ a +
      u ⬝ᵥ X₁ *ᵥ a) +
    t * ((δ *ᵥ u) ⬝ᵥ v - (κ *ᵥ v) ⬝ᵥ v - u ⬝ᵥ α *ᵥ v + u ⬝ᵥ β *ᵥ u) +
    N * N * t * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ b - β *ᵥ a) + (δ *ᵥ a - κ *ᵥ b) ⬝ᵥ (α *ᵥ v - β *ᵥ u)) +
    N * N * t * (2 * t) * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ v - β *ᵥ u)), ?_⟩
  simp only [matrixMatrixDef_108, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub,
    smul_add]
  linear_combination (N * (2 * t)) * (CoreArithmeticNs3954 + G2 - ArtinGaloisNs2546 - ArtinGaloisNs678 + CoreArithmeticNs2394)

private lemma matrix_eq_lem_620 {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem core_arithmetic_eq_of_matrix_lem_262 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * sumMatrixDef_6 τ' d₁ d₂ (P *ᵥ w) =
      s * sumMatrixDef_6 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    sumMatrixDef_6 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * sumMatrixDef_6 τ m₁ m₂ z := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← core_arithmetic_eq_lem_15176] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have witt_subspace_prop_lem_538 : z + τ *ᵥ m₁ + m₂ = z + v := by rw [core_arithmetic_eq_lem_15176]; abel
  have linear_recurrence_eq_lem_486 := matrix_linear_eq_of_matrix_lem_712 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have linear_recurrence_eq_lem_500 := matrix_linear_eq_of_matrix_lem_712 hτ' d₁ d₂ (P *ᵥ (z + v))
  have linear_recurrence_eq_lem_844 := matrix_linear_eq_of_matrix_lem_712 hτ m₁ m₂ z
  rw [hw] at linear_recurrence_eq_lem_500
  rw [witt_subspace_prop_lem_538] at linear_recurrence_eq_lem_844
  have e2 := matrix_eq_lem_620 linear_recurrence_eq_lem_500
  have matrix_linear_eq_lem_662 := matrix_eq_lem_620 linear_recurrence_eq_lem_844
  have matrix_linear_eq_lem_9940 : sumMatrixDef_6 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * sumMatrixDef_6 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [linear_recurrence_eq_lem_486, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have ArtinGaloisNs2390 : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have CoreArithmeticNs2740 : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have MatrixLinearNs2454 : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have PolynomialRingsNs136 : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := matrix_linear_eq_of_matrix_lem_204 hτ' _ _
  have PolynomialRingsNs1328 : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := matrix_linear_eq_of_matrix_lem_204 hN _ _
  have MatrixLinearNs1934 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [core_arithmetic_eq_lem_15176, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * ArtinGaloisNs2390 + (Real.pi * I) * PolynomialRingsNs136 + (Real.pi * I) * S1 +
      (Real.pi * I) * CoreArithmeticNs2740 + (2 * Real.pi * I) * MatrixLinearNs2454 + (Real.pi * I) * PolynomialRingsNs1328 + (Real.pi * I) * MatrixLinearNs1934
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        sumMatrixDef_6 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma core_arithmetic_eq_of_matrix_lem_484 {M : ℕ} (X : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ matrixDef_872 M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, matrixDef_872, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma core_arithmetic_eq_lem_22706 (u v : Fin g → ℤ) : matrixDef_858 (u + v) = matrixDef_858 u + matrixDef_858 v := by
  ext j; simp [matrixDef_858]

private lemma core_arithmetic_eq_lem_15804 (u v : Fin g → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℂ) = matrixDef_858 u ⬝ᵥ matrixDef_858 v := by
  simp [dotProduct, matrixDef_858]

private lemma core_arithmetic_eq_lem_5748 {M : ℕ} (a : Fin g → Fin M) :
    matrixDef_872 M a = (M : ℂ)⁻¹ • matrixDef_858 (fun j => ((a j : ℕ) : ℤ)) := by
  ext j; simp [matrixDef_872, matrixDef_858, div_eq_inv_mul]

private lemma core_arithmetic_eq_lem_964 {M : ℕ} (hM : 0 < M) (a b p q e : Fin g → ℤ) :
    ((M : ℂ)⁻¹ • matrixDef_858 a + matrixDef_858 p) ⬝ᵥ ((M : ℂ)⁻¹ • matrixDef_858 b + matrixDef_858 q) / 2 -
        ((M : ℂ)⁻¹ • matrixDef_858 a) ⬝ᵥ ((M : ℂ)⁻¹ • matrixDef_858 b) / 2 +
        ((M : ℂ)⁻¹ • matrixDef_858 a + matrixDef_858 p) ⬝ᵥ matrixDef_858 e =
      ((M : ℂ)⁻¹ • matrixDef_858 a) ⬝ᵥ matrixDef_858 (q + e) +
        ((p ⬝ᵥ b - a ⬝ᵥ q + (M : ℤ) * (p ⬝ᵥ q) : ℤ) : ℂ) / (2 * M) + ((p ⬝ᵥ e : ℤ) : ℂ) := by
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [core_arithmetic_eq_lem_22706, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, core_arithmetic_eq_lem_15804]
  field_simp
  ring

theorem core_arithmetic_prop_lem_3618 :
    CoreArithmeticNs3868.IsPolynomialRingsEqPred516 := by
  intro g N hN
  refine ⟨by dsimp only; omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  simp only at hKM
  obtain ⟨t, h_step_hyp_15548⟩ : ∃ t : ℕ, M = N * (2 * t) := by
    obtain ⟨k, hk⟩ := hKM
    exact ⟨k, by rw [hk]; ring⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at h_step_hyp_15548; omega
    · exact h
  have h_eq_hyp_6634 : (M : ℤ) = N * (2 * t) := by rw [h_step_hyp_15548]; push_cast; ring
  set r : ℤ := N * N * t with hr
  have hr0 : r ≠ 0 := by positivity
  have hT : ((M * N : ℕ) : ℤ) = 2 * r := by push_cast; rw [h_eq_hyp_6634, hr]; ring
  have hc : ∀ i j, ∃ k : ℤ, (γ - 1) i j = 2 * r * k := fun i j => by
    obtain ⟨k, hk⟩ := hcong i j
    exact ⟨k, by rw [hk, hT]⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      ∀ i j, (γ - 1) i j = 2 * r * Γ i j :=
    ⟨fun i j => (hc i j).choose, fun i j => (hc i j).choose_spec⟩
  set α := Γ.toBlocks₁₁ with hα
  set β := Γ.toBlocks₁₂ with hβ
  set κ := Γ.toBlocks₂₁ with hκ
  set δ := Γ.toBlocks₂₂ with hδ
  have hA₁ : γ.toBlocks₁₁ = 1 + (2 * r) • α := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inl.injEq] at this
    simp only [hα, toBlocks₁₁, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  have hB₁ : γ.toBlocks₁₂ = (2 * r) • β := by
    ext i j
    have := hΓ (Sum.inl i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hβ, toBlocks₁₂, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have hC₁ : γ.toBlocks₂₁ = (2 * r) • κ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inl j)
    simp only [Matrix.sub_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte, sub_zero] at this
    simp only [hκ, toBlocks₂₁, of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination this
  have h_le_hyp_11480 : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := core_arithmetic_eq_of_matrix_lem_682 hγ hr0 hA₁ hB₁ hC₁ h_le_hyp_11480
  obtain ⟨W, hW⟩ : ∃ W : CoreArithmeticNs3768 g M → ℤ, ∀ c, W c = matrixMatrixDef_108 α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))), fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [h_step_hyp_15548, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v core_arithmetic_eq_lem_15176 using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := core_arithmetic_eq_lem_15176 j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    obtain ⟨k, hk⟩ := core_arithmetic_dvd_of_matrix_lem_10 h₁ h₂ h₃ N t (fun j => ((c'.1 j : ℕ) : ℤ))
      (fun j => ((c'.2 j : ℕ) : ℤ)) u v
    have h_mem_hyp_1310 : W c = W c' + 2 * M * k := by
      rw [hW, hW, ha, hb, h_eq_hyp_6634]; linear_combination hk
    have schemes_curves_mem_lem_272 : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by ring⟩
    have hsplit : 2 * Real.pi * I * (((W c' + 2 * M * k : ℤ) : ℂ) / (2 * M)) =
        2 * Real.pi * I * ((W c' : ℂ) / (2 * M)) + 2 * Real.pi * I * (k : ℂ) := by
      push_cast
      field_simp
    simp only
    rw [h_mem_hyp_1310, hsplit, Complex.exp_add, schemes_curves_mem_lem_272, mul_one]
  have hact := matrix_linear_eq_lem_14128
  set MatrixLinearNs2194 := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with h_step_hyp_34548
  set MatrixLinearNs2072 := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set CoreArithmeticNs966 := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with h_compact_hyp_6
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with h_step_hyp_3686
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, h_step_hyp_34436, h_step_hyp_15192, h_mem_hyp_1184, hPQ, h_supp_mem_hyp_60⟩ := det_eq_of_matrix_lem_96 hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := core_arithmetic_eq_of_matrix_lem_564 hact torus_fourier_eq_lem_40
    convex_measure_eq_lem_7588 hγ hτ
  simp only [matrixDetMatrixDef_22, ← h_step_hyp_34548, ← hBc, ← h_compact_hyp_6, ← h_step_hyp_3686, ← hd₁, ← hd₂] at h_step_hyp_15192 h_mem_hyp_1184 hPQ h_supp_mem_hyp_60 hs h_step_hyp_34436
  set P := (matrixMatrixDef_46 γ τ)⁻¹ᵀ with hP
  set MatrixLinearNs1586 := CoreArithmeticNs966ᵀ * P with h_eq_hyp_1912
  refine ⟨P, fun z => s * exp (Real.pi * I * (z ⬝ᵥ MatrixLinearNs1586 *ᵥ z)),
    fun z => mul_ne_zero hs0 (Complex.exp_ne_zero _), fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set coreArithmeticDef_584 : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with h_step_hyp_45388
  set matrix_linear_eq_lem_11738 : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
  set e₁ : Fin g → ℤ := fun i => r * (κ * γ.toBlocks₂₂ᵀ) i i with he₁
  set e₂ : Fin g → ℤ := fun i => r * (γ.toBlocks₁₁ * βᵀ) i i with he₂
  have h_step_hyp_2502 : d₁ = matrixDef_858 e₁ := by
    ext i
    simp only [hd₁, he₁, matrixDef_858]
    rw [hC₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h_step_hyp_51322 : d₂ = matrixDef_858 e₂ := by
    ext i
    simp only [hd₂, he₂, matrixDef_858]
    rw [hB₁, transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h_step_hyp_61310 : Dc *ᵥ matrixDef_872 M c.1 - CoreArithmeticNs966 *ᵥ matrixDef_872 M c.2 =
      matrixDef_872 M c.1 + matrixDef_858 coreArithmeticDef_584 := by
    rw [h_step_hyp_3686, h_compact_hyp_6, core_arithmetic_eq_of_matrix_lem_484, core_arithmetic_eq_of_matrix_lem_484]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * coreArithmeticDef_584 j := by
      rw [h_le_hyp_11480, hC₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h_step_hyp_45388, Pi.sub_apply]
      rw [h_eq_hyp_6634, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, matrixDef_872, matrixDef_858]
    field_simp
    simp only [ha] at hIc
    linear_combination hIc
  have h_step_hyp_48096 : MatrixLinearNs2194 *ᵥ matrixDef_872 M c.2 - MatrixLinearNs2072 *ᵥ matrixDef_872 M c.1 =
      matrixDef_872 M c.2 + matrixDef_858 matrix_linear_eq_lem_11738 := by
    rw [h_step_hyp_34548, hBc, core_arithmetic_eq_of_matrix_lem_484, core_arithmetic_eq_of_matrix_lem_484]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * matrix_linear_eq_lem_11738 j := by
      rw [hA₁, hB₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hqv, Pi.sub_apply]
      rw [h_eq_hyp_6634, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, matrixDef_872, matrixDef_858]
    field_simp
    simp only [hb] at hIc
    linear_combination hIc
  have hx : matrixMatrixDef_50 γ τ *ᵥ (Dc *ᵥ matrixDef_872 M c.1 - CoreArithmeticNs966 *ᵥ matrixDef_872 M c.2) +
      (MatrixLinearNs2194 *ᵥ matrixDef_872 M c.2 - MatrixLinearNs2072 *ᵥ matrixDef_872 M c.1) =
      P *ᵥ (τ *ᵥ matrixDef_872 M c.1 + matrixDef_872 M c.2) := by
    rw [mulVec_add, mulVec_mulVec, h_mem_hyp_1184, h_step_hyp_15192, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * CoreArithmeticNs966 = MatrixLinearNs1586 := by
    have h := h_supp_mem_hyp_60.eq
    simp only [h_eq_hyp_1912, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + MatrixLinearNs1586 * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ matrixDef_872 M c.1 - CoreArithmeticNs966 *ᵥ matrixDef_872 M c.2) =
      matrixDef_872 M c.1 - MatrixLinearNs1586 *ᵥ (τ *ᵥ matrixDef_872 M c.1 + matrixDef_872 M c.2) := by
    have h_step_hyp_50370 : Pᵀ * Dc = 1 - MatrixLinearNs1586 * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_step_hyp_50370, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [h_step_hyp_61310, h_step_hyp_48096] at hx
  rw [h_step_hyp_61310] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ MatrixLinearNs1586 *ᵥ w))) *
      sumMatrixDef_6 (matrixMatrixDef_50 γ τ) d₁ d₂ (P *ᵥ w) = s * sumMatrixDef_6 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := core_arithmetic_eq_of_matrix_lem_262 hτ.1 hTs.1 h_supp_mem_hyp_60 d₁ d₂ s hs'
    (matrixDef_872 M c.1) (matrixDef_872 M c.2) _ _ z hx hy
  have hx1 : matrixDef_872 M c.1 + matrixDef_858 coreArithmeticDef_584 + matrixDef_858 e₁ =
      matrixDef_872 M c.1 + matrixDef_858 (coreArithmeticDef_584 + e₁) := by rw [core_arithmetic_eq_lem_22706, add_assoc]
  have hy1 : matrixDef_872 M c.2 + matrixDef_858 matrix_linear_eq_lem_11738 + matrixDef_858 e₂ =
      matrixDef_872 M c.2 + matrixDef_858 (matrix_linear_eq_lem_11738 + e₂) := by rw [core_arithmetic_eq_lem_22706, add_assoc]
  rw [h_step_hyp_2502, h_step_hyp_51322, hx1, hy1, matrix_linear_eq_of_matrix_lem_388, matrix_linear_eq_of_matrix_lem_910,
    core_arithmetic_eq_lem_5748 c.1, core_arithmetic_eq_lem_5748 c.2, core_arithmetic_eq_lem_964 hM] at hgen
  rw [show matrixMatrixDef_20 γ τ = matrixMatrixDef_50 γ τ from rfl, matrix_linear_eq_of_matrix_lem_1186,
    matrix_linear_eq_of_matrix_lem_1186, core_arithmetic_eq_lem_5748 c.1, core_arithmetic_eq_lem_5748 c.2]
  have h_cont_hyp_88 : W c = coreArithmeticDef_584 ⬝ᵥ b - a ⬝ᵥ matrix_linear_eq_lem_11738 + (M : ℤ) * (coreArithmeticDef_584 ⬝ᵥ matrix_linear_eq_lem_11738) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((coreArithmeticDef_584 ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨coreArithmeticDef_584 ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • matrixDef_858 a) ⬝ᵥ matrixDef_858 (matrix_linear_eq_lem_11738 + e₂))))
  rw [hgen]
  simp only [h_cont_hyp_88, ha, hb, mul_add, Complex.exp_add, hpe]
  ring

end Arithmetic2.AbelianHeights

