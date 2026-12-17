module

public import Proofs.Matrix.MatrixComplexContinuous
import Proofs.Matrix.MatrixDetComplexEq24
import Proofs.Matrix.MatrixDetComplexEq19
import Proofs.Measure.MeasurableMeasureIntegrable3
import Proofs.Matrix.MatrixComplexDerivLe9
import Proofs.Measure.MeasureIntegrableIntegralLe11
import Proofs.Matrix.MatrixComplex12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma eq_of_matrix_lem_771 (Z : Matrix (Fin g) (Fin g) ℤ) (x y : Fin g → ℤ) :
    (Z *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Zᵀ *ᵥ y := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma eq_of_matrix_lem_721 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {t : ℤ} (ht : t ≠ 0) {α β κ δ : Matrix (Fin g) (Fin g) ℤ}
    (hA : γ.toBlocks₁₁ = 1 + (2 * t) • α) (hB : γ.toBlocks₁₂ = (2 * t) • β)
    (hC : γ.toBlocks₂₁ = (2 * t) • κ) (hD : γ.toBlocks₂₂ = 1 + (2 * t) • δ) :
    βᵀ = β + (2 : ℤ) • (t • (β * αᵀ - α * βᵀ)) ∧ κᵀ = κ + (2 : ℤ) • (t • (κ * δᵀ - δ * κᵀ)) ∧
      δᵀ = α + (2 : ℤ) • (-α - t • (α * δᵀ - β * κᵀ)) := by
  obtain ⟨-, -, -, hAB, hCD, hAD⟩ :=
    of_matrix_lem_174 (mem_of_matrix_lem_34 hγ)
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

private def matrixDef_121 (α β κ δ : Matrix (Fin g) (Fin g) ℤ) (N M : ℤ) (a b : Fin g → ℤ) : ℤ :=
  (N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ b - a ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)) +
    M * ((N • (δ *ᵥ a - κ *ᵥ b)) ⬝ᵥ (N • (α *ᵥ b - β *ᵥ a)))

private lemma of_matrix_lem_319 {α β κ δ X₁ X₂ X₃ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : βᵀ = β + (2 : ℤ) • X₁) (h₂ : κᵀ = κ + (2 : ℤ) • X₂) (h₃ : δᵀ = α + (2 : ℤ) • X₃) (N t : ℤ)
    (a b u v : Fin g → ℤ) :
    2 * (N * (2 * t)) ∣ matrixDef_121 α β κ δ N (N * (2 * t)) (a + (2 * t) • u) (b + (2 * t) • v) -
      matrixDef_121 α β κ δ N (N * (2 * t)) a b := by
  have aux_sym_10825 : (δ *ᵥ u) ⬝ᵥ b = u ⬝ᵥ α *ᵥ b + 2 * (u ⬝ᵥ X₃ *ᵥ b) := by
    rw [eq_of_matrix_lem_771, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have G2 : (δ *ᵥ a) ⬝ᵥ v = a ⬝ᵥ α *ᵥ v + 2 * (a ⬝ᵥ X₃ *ᵥ v) := by
    rw [eq_of_matrix_lem_771, h₃, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have aux_sym_8878 : (κ *ᵥ v) ⬝ᵥ b = b ⬝ᵥ κ *ᵥ v := dotProduct_comm _ _
  have aux_sym_2249 : (κ *ᵥ b) ⬝ᵥ v = b ⬝ᵥ κ *ᵥ v + 2 * (b ⬝ᵥ X₂ *ᵥ v) := by
    rw [eq_of_matrix_lem_771, h₂, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have aux_sym_6404 : a ⬝ᵥ β *ᵥ u = u ⬝ᵥ β *ᵥ a + 2 * (u ⬝ᵥ X₁ *ᵥ a) := by
    rw [dotProduct_comm, eq_of_matrix_lem_771, h₁, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  refine ⟨(u ⬝ᵥ X₃ *ᵥ b + a ⬝ᵥ X₃ *ᵥ v - b ⬝ᵥ κ *ᵥ v - b ⬝ᵥ X₂ *ᵥ v + u ⬝ᵥ β *ᵥ a +
      u ⬝ᵥ X₁ *ᵥ a) +
    t * ((δ *ᵥ u) ⬝ᵥ v - (κ *ᵥ v) ⬝ᵥ v - u ⬝ᵥ α *ᵥ v + u ⬝ᵥ β *ᵥ u) +
    N * N * t * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ b - β *ᵥ a) + (δ *ᵥ a - κ *ᵥ b) ⬝ᵥ (α *ᵥ v - β *ᵥ u)) +
    N * N * t * (2 * t) * ((δ *ᵥ u - κ *ᵥ v) ⬝ᵥ (α *ᵥ v - β *ᵥ u)), ?_⟩
  simp only [matrixDef_121, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_sub,
    smul_add]
  linear_combination (N * (2 * t)) * (aux_sym_10825 + G2 - aux_sym_8878 - aux_sym_2249 + aux_sym_6404)

private lemma exp_eq_of_complex_lem_4 {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem exp_of_matrix_complex_lem_3 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * matrixComplexExpDef_12 τ' d₁ d₂ (P *ᵥ w) =
      s * matrixComplexExpDef_12 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    matrixComplexExpDef_12 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * matrixComplexExpDef_12 τ m₁ m₂ z := by
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← aux_sym_6589] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have aux_sym_6080 : z + τ *ᵥ m₁ + m₂ = z + v := by rw [aux_sym_6589]; abel
  have aux_sym_5336 := exp_of_matrix_complex_lem_7 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have aux_sym_5555 := exp_of_matrix_complex_lem_7 hτ' d₁ d₂ (P *ᵥ (z + v))
  have aux_sym_9236 := exp_of_matrix_complex_lem_7 hτ m₁ m₂ z
  rw [hw] at aux_sym_5555
  rw [aux_sym_6080] at aux_sym_9236
  have e2 := exp_eq_of_complex_lem_4 aux_sym_5555
  have aux_sym_755 := exp_eq_of_complex_lem_4 aux_sym_9236
  have aux_sym_7858 : matrixComplexExpDef_12 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * matrixComplexExpDef_12 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [aux_sym_5336, e2, aux_sym_7858, aux_sym_755]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have aux_sym_8303 : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have aux_sym_7370 : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have aux_sym_9301 : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have aux_sym_448 : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := eq_of_complex_lem_152 hτ' _ _
  have aux_sym_6087 : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := eq_of_complex_lem_152 hN _ _
  have aux_sym_7618 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [aux_sym_6589, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * aux_sym_8303 + (Real.pi * I) * aux_sym_448 + (Real.pi * I) * S1 +
      (Real.pi * I) * aux_sym_7370 + (2 * Real.pi * I) * aux_sym_9301 + (Real.pi * I) * aux_sym_6087 + (Real.pi * I) * aux_sym_7618
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        matrixComplexExpDef_12 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma complex_of_matrix_lem_45 {M : ℕ} (X : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ complexDef_611 M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, complexDef_611, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma aux_eq_lem_14636 (u v : Fin g → ℤ) : complexDef_594 (u + v) = complexDef_594 u + complexDef_594 v := by
  ext j; simp [complexDef_594]

private lemma complex_eq_lem_465 (u v : Fin g → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℂ) = complexDef_594 u ⬝ᵥ complexDef_594 v := by
  simp [dotProduct, complexDef_594]

private lemma complex_eq_lem_182 {M : ℕ} (a : Fin g → Fin M) :
    complexDef_611 M a = (M : ℂ)⁻¹ • complexDef_594 (fun j => ((a j : ℕ) : ℤ)) := by
  ext j; simp [complexDef_611, complexDef_594, div_eq_inv_mul]

private lemma complex_lem_14 {M : ℕ} (hM : 0 < M) (a b p q e : Fin g → ℤ) :
    ((M : ℂ)⁻¹ • complexDef_594 a + complexDef_594 p) ⬝ᵥ ((M : ℂ)⁻¹ • complexDef_594 b + complexDef_594 q) / 2 -
        ((M : ℂ)⁻¹ • complexDef_594 a) ⬝ᵥ ((M : ℂ)⁻¹ • complexDef_594 b) / 2 +
        ((M : ℂ)⁻¹ • complexDef_594 a + complexDef_594 p) ⬝ᵥ complexDef_594 e =
      ((M : ℂ)⁻¹ • complexDef_594 a) ⬝ᵥ complexDef_594 (q + e) +
        ((p ⬝ᵥ b - a ⬝ᵥ q + (M : ℤ) * (p ⬝ᵥ q) : ℤ) : ℂ) / (2 * M) + ((p ⬝ᵥ e : ℤ) : ℂ) := by
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [aux_eq_lem_14636, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, complex_eq_lem_465]
  field_simp
  ring

private theorem matrix_complex_ne_zero_lem (g N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
      ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
        AuxNs5772 (M * N) γ → ∃ ε : aux_sym_10374 g M → ℂ, (∀ c, ε c ≠ 0) ∧
          (∀ c c', auxDef_3789 M N c c' → ε c = ε c') ∧
          ∀ τ, AuxNs1421 τ → ∃ s : ℂ, s ≠ 0 ∧ ∀ z c,
            aux_sym_3667 M (matrixComplexDef_3 γ τ) ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z) c =
              s * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
                (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * aux_sym_3667 M τ z c := by
  refine ⟨2 * N, by omega, fun M hM hKM _ γ hγ hcong => ?_⟩
  obtain ⟨t, h_step_13727⟩ : ∃ t : ℕ, M = N * (2 * t) := by
    obtain ⟨k, hk⟩ := hKM
    exact ⟨k, by rw [hk]; ring⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at h_step_13727; omega
    · exact h
  have h_step_38121 : (M : ℤ) = N * (2 * t) := by rw [h_step_13727]; push_cast; ring
  set r : ℤ := N * N * t with hr
  have hr0 : r ≠ 0 := by positivity
  have hT : ((M * N : ℕ) : ℤ) = 2 * r := by push_cast; rw [h_step_38121, hr]; ring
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
  have h_step_41229 : γ.toBlocks₂₂ = 1 + (2 * r) • δ := by
    ext i j
    have := hΓ (Sum.inr i) (Sum.inr j)
    simp only [Matrix.sub_apply, Matrix.one_apply, Sum.inr.injEq] at this
    simp only [hδ, toBlocks₂₂, of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination this
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_matrix_lem_721 hγ hr0 hA₁ hB₁ hC₁ h_step_41229
  obtain ⟨W, hW⟩ : ∃ W : aux_sym_10374 g M → ℤ, ∀ c, W c = matrixDef_121 α β κ δ N M
      (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ)) := ⟨_, fun _ => rfl⟩
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun c => exp (2 * Real.pi * I * ((W c : ℂ) / (2 * M))),
    fun _ => Complex.exp_ne_zero _, fun c c' hcc => ?_,
    fun τ hτ => ?_⟩
  ·
    have hMN : ((M / N : ℕ) : ℤ) = 2 * t := by
      rw [h_step_13727, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    choose u hu using fun j => (hcc j).1
    choose v aux_sym_6589 using fun j => (hcc j).2
    have ha : (fun j => ((c.1 j : ℕ) : ℤ)) = (fun j => ((c'.1 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • u := by
      ext j; have := hu j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    have hb : (fun j => ((c.2 j : ℕ) : ℤ)) = (fun j => ((c'.2 j : ℕ) : ℤ)) + (2 * (t : ℤ)) • v := by
      ext j; have := aux_sym_6589 j; rw [hMN] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this
    obtain ⟨k, hk⟩ := of_matrix_lem_319 h₁ h₂ h₃ N t (fun j => ((c'.1 j : ℕ) : ℤ))
      (fun j => ((c'.2 j : ℕ) : ℤ)) u v
    have h_step_15942 : W c = W c' + 2 * M * k := by
      rw [hW, hW, ha, hb, h_step_38121]; linear_combination hk
    have aux_sym_6640 : exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by ring⟩
    have hsplit : 2 * Real.pi * I * (((W c' + 2 * M * k : ℤ) : ℂ) / (2 * M)) =
        2 * Real.pi * I * ((W c' : ℂ) / (2 * M)) + 2 * Real.pi * I * (k : ℂ) := by
      push_cast
      field_simp
    simp only
    rw [h_step_15942, hsplit, Complex.exp_add, aux_sym_6640, mul_one]
  have hact := aux_lem_33507
  set aux_sym_8442 := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with h_step_30459
  set aux_sym_7990 := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hBc
  set aux_sym_2428 := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with h_step_10688
  set Dc := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with h_step_3241
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  obtain ⟨hTs, h_step_30355, h_step_13420, h_step_14665, hPQ, h_step_38299⟩ := det_eq_of_matrix_complex_lem_8 hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := complex_exp_ne_zero_of_matrix_lem hact aux_lem_28445
    aux_lem_32920 hγ hτ
  simp only [matrixComplexDef_197, ← h_step_30459, ← hBc, ← h_step_10688, ← h_step_3241, ← hd₁, ← hd₂] at h_step_13420 h_step_14665 hPQ h_step_38299 hs h_step_30355
  set P := (matrixComplexDef_19 γ τ)⁻¹ᵀ with hP
  set AuxStruct196 := aux_sym_2428ᵀ * P with h_step_10881
  refine ⟨s, hs0, fun z c => ?_⟩
  set a : Fin g → ℤ := fun j => ((c.1 j : ℕ) : ℤ) with ha
  set b : Fin g → ℤ := fun j => ((c.2 j : ℕ) : ℤ) with hb
  set aux_sym_2167 : Fin g → ℤ := (N : ℤ) • (δ *ᵥ a - κ *ᵥ b) with h_step_40064
  set aux_sym_9275 : Fin g → ℤ := (N : ℤ) • (α *ᵥ b - β *ᵥ a) with hqv
  set e₁ : Fin g → ℤ := fun i => r * (κ * γ.toBlocks₂₂ᵀ) i i with he₁
  set e₂ : Fin g → ℤ := fun i => r * (γ.toBlocks₁₁ * βᵀ) i i with he₂
  have h_step_2149 : d₁ = complexDef_594 e₁ := by
    ext i
    simp only [hd₁, he₁, complexDef_594]
    rw [hC₁, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h_step_45443 : d₂ = complexDef_594 e₂ := by
    ext i
    simp only [hd₂, he₂, complexDef_594]
    rw [hB₁, transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h_step_54247 : Dc *ᵥ complexDef_611 M c.1 - aux_sym_2428 *ᵥ complexDef_611 M c.2 =
      complexDef_611 M c.1 + complexDef_594 aux_sym_2167 := by
    rw [h_step_3241, h_step_10688, complex_of_matrix_lem_45, complex_of_matrix_lem_45]
    ext j
    have hI : (γ.toBlocks₂₂ *ᵥ a) j - (γ.toBlocks₂₁ *ᵥ b) j = a j + M * aux_sym_2167 j := by
      rw [h_step_41229, hC₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h_step_40064, Pi.sub_apply]
      rw [h_step_38121, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, complexDef_611, complexDef_594]
    field_simp
    simp only [ha] at hIc
    linear_combination hIc
  have h_step_42552 : aux_sym_8442 *ᵥ complexDef_611 M c.2 - aux_sym_7990 *ᵥ complexDef_611 M c.1 =
      complexDef_611 M c.2 + complexDef_594 aux_sym_9275 := by
    rw [h_step_30459, hBc, complex_of_matrix_lem_45, complex_of_matrix_lem_45]
    ext j
    have hI : (γ.toBlocks₁₁ *ᵥ b) j - (γ.toBlocks₁₂ *ᵥ a) j = b j + M * aux_sym_9275 j := by
      rw [hA₁, hB₁]
      simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hqv, Pi.sub_apply]
      rw [h_step_38121, hr]
      ring
    have hIc := congrArg (Int.cast : ℤ → ℂ) hI
    push_cast at hIc
    simp only [Pi.sub_apply, Pi.add_apply, complexDef_611, complexDef_594]
    field_simp
    simp only [hb] at hIc
    linear_combination hIc
  have hx : matrixComplexDef_22 γ τ *ᵥ (Dc *ᵥ complexDef_611 M c.1 - aux_sym_2428 *ᵥ complexDef_611 M c.2) +
      (aux_sym_8442 *ᵥ complexDef_611 M c.2 - aux_sym_7990 *ᵥ complexDef_611 M c.1) =
      P *ᵥ (τ *ᵥ complexDef_611 M c.1 + complexDef_611 M c.2) := by
    rw [mulVec_add, mulVec_mulVec, h_step_14665, h_step_13420, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * aux_sym_2428 = AuxStruct196 := by
    have h := h_step_38299.eq
    simp only [h_step_10881, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * Dc + AuxStruct196 * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (Dc *ᵥ complexDef_611 M c.1 - aux_sym_2428 *ᵥ complexDef_611 M c.2) =
      complexDef_611 M c.1 - AuxStruct196 *ᵥ (τ *ᵥ complexDef_611 M c.1 + complexDef_611 M c.2) := by
    have h_step_44587 : Pᵀ * Dc = 1 - AuxStruct196 * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_step_44587, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  rw [h_step_54247, h_step_42552] at hx
  rw [h_step_54247] at hy
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ AuxStruct196 *ᵥ w))) *
      matrixComplexExpDef_12 (matrixComplexDef_22 γ τ) d₁ d₂ (P *ᵥ w) = s * matrixComplexExpDef_12 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := exp_of_matrix_complex_lem_3 hτ.1 hTs.1 h_step_38299 d₁ d₂ s hs'
    (complexDef_611 M c.1) (complexDef_611 M c.2) _ _ z hx hy
  have hx1 : complexDef_611 M c.1 + complexDef_594 aux_sym_2167 + complexDef_594 e₁ =
      complexDef_611 M c.1 + complexDef_594 (aux_sym_2167 + e₁) := by rw [aux_eq_lem_14636, add_assoc]
  have hy1 : complexDef_611 M c.2 + complexDef_594 aux_sym_9275 + complexDef_594 e₂ =
      complexDef_611 M c.2 + complexDef_594 (aux_sym_9275 + e₂) := by rw [aux_eq_lem_14636, add_assoc]
  rw [h_step_2149, h_step_45443, hx1, hy1, eq_of_matrix_complex_lem_79, exp_of_matrix_complex_lem_11,
    complex_eq_lem_182 c.1, complex_eq_lem_182 c.2, complex_lem_14 hM] at hgen
  rw [show matrixComplexDef_3 γ τ = matrixComplexDef_22 γ τ from rfl, eq_of_matrix_complex_lem_252,
    eq_of_matrix_complex_lem_252, complex_eq_lem_182 c.1, complex_eq_lem_182 c.2]
  have h_step_16388 : W c = aux_sym_2167 ⬝ᵥ b - a ⬝ᵥ aux_sym_9275 + (M : ℤ) * (aux_sym_2167 ⬝ᵥ aux_sym_9275) := by rw [hW]; rfl
  have hpe : exp (2 * Real.pi * I * ((aux_sym_2167 ⬝ᵥ e₂ : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨aux_sym_2167 ⬝ᵥ e₂, by ring⟩
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * I *
    (((M : ℂ)⁻¹ • complexDef_594 a) ⬝ᵥ complexDef_594 (aux_sym_9275 + e₂))))
  rw [hgen]
  simp only [h_step_16388, ha, hb, mul_add, Complex.exp_add, hpe]
  ring


private lemma eq_of_matrix_complex_lem_30 {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_step_13602 : τ₀.IsSymm) : matrixComplexSumDef_16 τ₀ (matrixComplexDef_112 (τ - τ₀)) = τ := by
  change τ₀ + matrixComplexSumDef_14 (matrixComplexDef_112 (τ - τ₀)) = τ
  rw [eq_of_matrix_complex_lem_151 (hτ.sub h_step_13602)]
  abel

private lemma continuous_lem_183 : Continuous (matrixComplexDef_112 (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold matrixComplexDef_112
  split_ifs <;> fun_prop

private theorem matrix_complex_lem_37 (M : ℕ) (c : aux_sym_10374 g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => aux_sym_3667 M x.1 x.2 c)
      {x | AuxNs1421 x.1} := by
  intro x₀ hx₀
  have h_step_13169 : AuxNs1421 x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := aux_lem_2214 g M x₀.1 h_step_13169
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (auxDef_8359 g → ℂ) × (Fin g → ℂ) :=
    fun x => (matrixComplexDef_112 (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuous_lem_183.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : matrixComplexDef_112 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [matrixComplexDef_112]
  have hmem : φ x₀ ∈ Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : AuxNs1421 x.1 := hx
    simp only [Function.comp_apply, φ, eq_of_matrix_complex_lem_30 hx'.1 h_step_13169.1]
  · simp only [Function.comp_apply, φ, eq_of_matrix_complex_lem_30 h_step_13169.1 h_step_13169.1]

private lemma continuous_of_matrix_complex_lem_6 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_13602 : AuxNs1421 τ₀) :
    ContinuousAt (fun τ => (matrixComplexDef_19 γ τ)⁻¹) τ₀ := by
  have hu := (aux_lem_33507 g γ hγ τ₀ h_step_13602).1
  have hd : Continuous (matrixComplexDef_19 γ) := by
    unfold matrixComplexDef_19
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuous_of_matrix_complex_lem_5
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_13602 : AuxNs1421 τ₀) :
    ContinuousAt (fun τ => (matrixComplexDef_19 γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuous_of_matrix_complex_lem_6 hγ h_step_13602)

private lemma continuous_of_matrix_complex_lem_7 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_13602 : AuxNs1421 τ₀) :
    ContinuousAt (matrixComplexDef_3 γ) τ₀ := by
  have hn : Continuous (matrixComplexDef_17 γ) := by
    unfold matrixComplexDef_17
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuous_of_matrix_complex_lem_6 hγ h_step_13602))

private theorem continuous_of_matrix_complex_lem_4 {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : aux_sym_10374 g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, AuxNs1421 τ → ∀ z c,
      aux_sym_3667 M (matrixComplexDef_3 γ τ) ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * aux_sym_3667 M τ z c) :
    ContinuousOn S {τ | AuxNs1421 τ} := by
  intro τ₀ h_step_13602
  have h_step_53595 : AuxNs1421 τ₀ := h_step_13602
  let c₀ : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := aux_lem_32920 g M τ₀ h_step_53595 c₀
  have hθ := matrix_complex_lem_37 M c₀
  have hP := continuous_of_matrix_complex_lem_5 hγ h_step_53595
  have hden : ContinuousWithinAt (fun τ => aux_sym_3667 M τ z₀ c₀) {τ | AuxNs1421 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => aux_sym_3667 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) h_step_53595)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have h_step_27897 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have aux_sym_5060 : ContinuousAt (fun τ => (matrixComplexDef_3 γ τ, (matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuous_of_matrix_complex_lem_7 hγ h_step_53595).prodMk (h_step_27897.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => aux_sym_3667 M (matrixComplexDef_3 γ τ) ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | AuxNs1421 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => aux_sym_3667 M x.1 x.2 c₀)
      (f := fun τ => (matrixComplexDef_3 γ τ, (matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (aux_lem_33507 g γ hγ τ₀ h_step_53595).2.1) aux_sym_5060.continuousWithinAt
      (fun τ (hτ : AuxNs1421 τ) => (aux_lem_33507 g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have aux_sym_4200 := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | AuxNs1421 τ})
  have aux_sym_8036 : ∀ᶠ τ in nhdsWithin τ₀ {τ | AuxNs1421 τ}, aux_sym_3667 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((aux_sym_4200.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [aux_sym_8036, self_mem_nhdsWithin] with τ hτ h_step_24743
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ h_step_24743 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ h_step_53595 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring

theorem aux_lem_12739 : matrixComplexContinuousDef_5 := by
  intro g N hN
  obtain ⟨K, hK, hT⟩ := matrix_complex_ne_zero_lem g N hN
  refine ⟨K, hK, fun M hM hKM hNM γ hγ hcong => ?_⟩
  obtain ⟨ε, hε0, hε, hτ⟩ := hT M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : AuxNs1421 τ then (hτ τ h).choose else 0
  have hS : ∀ τ, AuxNs1421 τ → S τ ≠ 0 ∧ ∀ z c,
      aux_sym_3667 M (matrixComplexDef_3 γ τ) ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * aux_sym_3667 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := continuous_of_matrix_complex_lem_4 hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (matrixComplexDef_19 γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (matrixComplexDef_19 γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuous_of_matrix_complex_lem_5 hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuous_of_matrix_complex_lem_5 hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end aux_sym_5167.aux_sym_6953
