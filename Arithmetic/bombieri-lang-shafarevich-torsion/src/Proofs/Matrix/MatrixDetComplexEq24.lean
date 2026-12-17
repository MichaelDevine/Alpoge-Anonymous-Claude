module
public import Proofs.Matrix.MatrixSubmoduleComplex
public import Proofs.Matrix.MatrixFinsetSumMem
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma exp_eq_of_complex_lem_8 {t x y u v w : ℂ} (h : x + y + w = u + v) :
    exp x * (exp y * t) * exp w = exp u * (t * exp v) := by
  calc exp x * (exp y * t) * exp w = t * exp (x + y + w) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = exp u * (t * exp v) := by rw [h, Complex.exp_add]; ring

abbrev matrixComplexDef_197 (A : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  A.map (Int.cast : ℤ → ℂ)

private lemma eq_of_matrix_lem_430 (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    complexDef_594 (A *ᵥ n) = matrixComplexDef_197 A *ᵥ complexDef_594 n := by
  ext j
  simp [complexDef_594, mulVec, dotProduct]

private lemma aux_eq_lem_3316 (n : Fin g → ℤ) : complexDef_594 (-n) = -complexDef_594 n := by
  ext j
  simp [complexDef_594]

private lemma eq_of_matrix_complex_lem_64 (M : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Mᵀ *ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem exp_of_matrix_complex_lem {τ' P : Matrix (Fin g) (Fin g) ℂ}
    {A C : Matrix (Fin g) (Fin g) ℤ} (hτ' : τ'.IsSymm)
    (hP : P = matrixComplexDef_197 A - τ' * matrixComplexDef_197 C) (hN : ((matrixComplexDef_197 C)ᵀ * P).IsSymm)
    (a b α : Fin g → ℂ)
    (ha : ∀ n : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ complexDef_594 (A *ᵥ n)) +
        2 * Real.pi * I * (b ⬝ᵥ complexDef_594 (C *ᵥ n)) -
        Real.pi * I * (complexDef_594 n ⬝ᵥ ((matrixComplexDef_197 C)ᵀ * matrixComplexDef_197 A) *ᵥ complexDef_594 n)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ complexDef_594 n)))
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixComplexExpDef_12 τ' a b (P *ᵥ (z + complexDef_594 n)) *
        exp (-(Real.pi * I * ((z + complexDef_594 n) ⬝ᵥ ((matrixComplexDef_197 C)ᵀ * P) *ᵥ (z + complexDef_594 n)))) =
      exp (2 * Real.pi * I * (α ⬝ᵥ complexDef_594 n)) *
        (matrixComplexExpDef_12 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((matrixComplexDef_197 C)ᵀ * P) *ᵥ z)))) := by
  set N := (matrixComplexDef_197 C)ᵀ * P with h_step_50861
  set aux_sym_8261 := complexDef_594 n
  have hsplit : P *ᵥ (z + aux_sym_8261) = P *ᵥ z + τ' *ᵥ complexDef_594 (-(C *ᵥ n)) + complexDef_594 (A *ᵥ n) := by
    rw [aux_eq_lem_3316, eq_of_matrix_lem_430, eq_of_matrix_lem_430, hP]
    simp only [mulVec_add, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hsplit, exp_of_matrix_complex_lem_5, exp_of_matrix_complex_lem_9 hτ', ← ha n]
  have f1 : complexDef_594 (-(C *ᵥ n)) ⬝ᵥ τ' *ᵥ complexDef_594 (-(C *ᵥ n)) =
      aux_sym_8261 ⬝ᵥ ((matrixComplexDef_197 C)ᵀ * matrixComplexDef_197 A) *ᵥ aux_sym_8261 - aux_sym_8261 ⬝ᵥ N *ᵥ aux_sym_8261 := by
    rw [aux_eq_lem_3316, eq_of_matrix_lem_430, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      eq_of_matrix_complex_lem_64, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      show τ' * matrixComplexDef_197 C = matrixComplexDef_197 A - P by rw [hP]; abel, Matrix.mul_sub, sub_mulVec,
      dotProduct_sub]
  have f2 : complexDef_594 (-(C *ᵥ n)) ⬝ᵥ (P *ᵥ z + b) = -(aux_sym_8261 ⬝ᵥ N *ᵥ z) -
      b ⬝ᵥ complexDef_594 (C *ᵥ n) := by
    rw [aux_eq_lem_3316, neg_dotProduct, dotProduct_add, h_step_50861, ← mulVec_mulVec,
      ← eq_of_matrix_complex_lem_64, dotProduct_comm (complexDef_594 (C *ᵥ n)) b, eq_of_matrix_lem_430]
    ring
  have aux_sym_9157 : (z + aux_sym_8261) ⬝ᵥ N *ᵥ (z + aux_sym_8261) = z ⬝ᵥ N *ᵥ z + 2 * (aux_sym_8261 ⬝ᵥ N *ᵥ z) + aux_sym_8261 ⬝ᵥ N *ᵥ aux_sym_8261 := by
    have := eq_of_complex_lem_152 hN z aux_sym_8261
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  refine exp_eq_of_complex_lem_8 ?_
  rw [f1, f2, aux_sym_9157]
  ring

private theorem exp_of_matrix_complex_lem_16 {τ τ' P : Matrix (Fin g) (Fin g) ℂ}
    {B C D : Matrix (Fin g) (Fin g) ℤ} (hτ : τ.IsSymm) (hτ' : τ'.IsSymm)
    (hP : P * τ = τ' * matrixComplexDef_197 D - matrixComplexDef_197 B)
    (hQ : ((matrixComplexDef_197 D)ᵀ + τ * (matrixComplexDef_197 C)ᵀ) * P = 1)
    (hN : ((matrixComplexDef_197 C)ᵀ * P).IsSymm) (a b β : Fin g → ℂ)
    (hb : ∀ m : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ complexDef_594 (-(B *ᵥ m))) -
        2 * Real.pi * I * (b ⬝ᵥ complexDef_594 (D *ᵥ m)) -
        Real.pi * I * (complexDef_594 m ⬝ᵥ ((matrixComplexDef_197 D)ᵀ * matrixComplexDef_197 B) *ᵥ complexDef_594 m)) =
      exp (-(2 * Real.pi * I * (β ⬝ᵥ complexDef_594 m))))
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixComplexExpDef_12 τ' a b (P *ᵥ (z + τ *ᵥ complexDef_594 m)) *
        exp (-(Real.pi * I * ((z + τ *ᵥ complexDef_594 m) ⬝ᵥ ((matrixComplexDef_197 C)ᵀ * P) *ᵥ
          (z + τ *ᵥ complexDef_594 m)))) =
      exp (-(Real.pi * I * (complexDef_594 m ⬝ᵥ τ *ᵥ complexDef_594 m)) -
          2 * Real.pi * I * (complexDef_594 m ⬝ᵥ (z + β))) *
        (matrixComplexExpDef_12 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((matrixComplexDef_197 C)ᵀ * P) *ᵥ z)))) := by
  set N := (matrixComplexDef_197 C)ᵀ * P with h_step_50861
  set mv := complexDef_594 m
  have hsplit : P *ᵥ (z + τ *ᵥ mv) =
      P *ᵥ z + τ' *ᵥ complexDef_594 (D *ᵥ m) + complexDef_594 (-(B *ᵥ m)) := by
    rw [aux_eq_lem_3316, eq_of_matrix_lem_430, eq_of_matrix_lem_430, mulVec_add, mulVec_mulVec, hP,
      sub_mulVec, ← mulVec_mulVec]
    abel
  rw [hsplit, exp_of_matrix_complex_lem_5, exp_of_matrix_complex_lem_9 hτ']
  have hb' := hb m
  have hQ' : (matrixComplexDef_197 D)ᵀ * P + τ * (N) = 1 := by
    rw [h_step_50861, ← Matrix.mul_assoc, ← Matrix.add_mul]; exact hQ
  have aux_sym_10082 : complexDef_594 (D *ᵥ m) ⬝ᵥ τ' *ᵥ complexDef_594 (D *ᵥ m) +
      (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) = mv ⬝ᵥ τ *ᵥ mv + mv ⬝ᵥ ((matrixComplexDef_197 D)ᵀ * matrixComplexDef_197 B) *ᵥ mv := by
    rw [eq_of_matrix_lem_430, eq_of_matrix_complex_lem_64, eq_of_matrix_complex_lem_64, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hτ.eq, ← dotProduct_add, ← add_mulVec]
    have : (matrixComplexDef_197 D)ᵀ * τ' * matrixComplexDef_197 D + τ * N * τ =
        τ + (matrixComplexDef_197 D)ᵀ * matrixComplexDef_197 B := by
      rw [Matrix.mul_assoc _ τ', show τ' * matrixComplexDef_197 D = P * τ + matrixComplexDef_197 B by
        rw [hP]; abel, Matrix.mul_add, ← Matrix.mul_assoc, add_right_comm, ← Matrix.add_mul, hQ',
        Matrix.one_mul]
    rw [this, add_mulVec, dotProduct_add]
  have g2 : complexDef_594 (D *ᵥ m) ⬝ᵥ P *ᵥ z + (τ *ᵥ mv) ⬝ᵥ N *ᵥ z = mv ⬝ᵥ z := by
    rw [eq_of_matrix_lem_430, eq_of_matrix_complex_lem_64, eq_of_matrix_complex_lem_64, mulVec_mulVec, mulVec_mulVec,
      hτ.eq, ← dotProduct_add, ← add_mulVec, hQ', one_mulVec]
  have aux_sym_9157 : (z + τ *ᵥ mv) ⬝ᵥ N *ᵥ (z + τ *ᵥ mv) =
      z ⬝ᵥ N *ᵥ z + 2 * ((τ *ᵥ mv) ⬝ᵥ N *ᵥ z) + (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) := by
    have := eq_of_complex_lem_152 hN z (τ *ᵥ mv)
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  have hu : exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ (z + β))) =
      exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ z) +
        (2 * Real.pi * I * (a ⬝ᵥ complexDef_594 (-(B *ᵥ m))) -
          2 * Real.pi * I * (b ⬝ᵥ complexDef_594 (D *ᵥ m)) -
          Real.pi * I * (mv ⬝ᵥ ((matrixComplexDef_197 D)ᵀ * matrixComplexDef_197 B) *ᵥ mv))) := by
    rw [Complex.exp_add _ (_ - _), hb', ← Complex.exp_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm mv β]
    ring
  rw [hu]
  refine exp_eq_of_complex_lem_8 ?_
  rw [aux_sym_9157, dotProduct_add, dotProduct_comm (complexDef_594 (D *ᵥ m)) b]
  linear_combination (-(↑Real.pi * I)) * aux_sym_10082 - 2 * ↑Real.pi * I * g2

private lemma eq_of_matrix_lem_394 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    (matrixComplexDef_197 A)ᵀ * matrixComplexDef_197 C = (matrixComplexDef_197 C)ᵀ * matrixComplexDef_197 A ∧
      (matrixComplexDef_197 B)ᵀ * matrixComplexDef_197 D = (matrixComplexDef_197 D)ᵀ * matrixComplexDef_197 B ∧
      (matrixComplexDef_197 A)ᵀ * matrixComplexDef_197 D - (matrixComplexDef_197 C)ᵀ * matrixComplexDef_197 B = 1 ∧
      matrixComplexDef_197 C * (matrixComplexDef_197 D)ᵀ = matrixComplexDef_197 D * (matrixComplexDef_197 C)ᵀ ∧
      (matrixComplexDef_197 D)ᵀ * matrixComplexDef_197 A - (matrixComplexDef_197 B)ᵀ * matrixComplexDef_197 C = 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := of_matrix_lem_174 h
  have h₆ := eq_of_matrix_lem_164 h
  have hc : ∀ X Y : Matrix (Fin g) (Fin g) ℤ, X = Y → matrixComplexDef_197 X = matrixComplexDef_197 Y :=
    fun X Y hXY => by rw [hXY]
  have hmul : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      matrixComplexDef_197 (X * Y) = matrixComplexDef_197 X * matrixComplexDef_197 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      matrixComplexDef_197 (X - Y) = matrixComplexDef_197 X - matrixComplexDef_197 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_sub X Y
  have aux_sym_3753 : matrixComplexDef_197 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  have aux_sym_6778 : ∀ X : Matrix (Fin g) (Fin g) ℤ, matrixComplexDef_197 Xᵀ = (matrixComplexDef_197 X)ᵀ :=
    fun X => Matrix.transpose_map
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hc _ _ h₁; rwa [hmul, hmul, aux_sym_6778, aux_sym_6778] at this
  · have := hc _ _ h₂; rwa [hmul, hmul, aux_sym_6778, aux_sym_6778] at this
  · have := hc _ _ h₃; rwa [hsub, hmul, hmul, aux_sym_6778, aux_sym_6778, aux_sym_3753] at this
  · have := hc _ _ h₅; rwa [hmul, hmul, aux_sym_6778, aux_sym_6778] at this
  · have := hc _ _ h₆; rwa [hsub, hmul, hmul, aux_sym_6778, aux_sym_6778, aux_sym_3753] at this

theorem det_eq_of_matrix_complex_lem_8 (hact : matrixDetComplexDef_61)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    AuxNs1421 (matrixComplexDef_22 γ τ) ∧ IsUnit ((matrixComplexDef_19 γ τ)⁻¹ᵀ).det ∧
      (matrixComplexDef_19 γ τ)⁻¹ᵀ =
        matrixComplexDef_197 γ.toBlocks₁₁ - matrixComplexDef_22 γ τ * matrixComplexDef_197 γ.toBlocks₂₁ ∧
      (matrixComplexDef_19 γ τ)⁻¹ᵀ * τ =
        matrixComplexDef_22 γ τ * matrixComplexDef_197 γ.toBlocks₂₂ - matrixComplexDef_197 γ.toBlocks₁₂ ∧
      ((matrixComplexDef_197 γ.toBlocks₂₂)ᵀ + τ * (matrixComplexDef_197 γ.toBlocks₂₁)ᵀ) *
        (matrixComplexDef_19 γ τ)⁻¹ᵀ = 1 ∧
      ((matrixComplexDef_197 γ.toBlocks₂₁)ᵀ * (matrixComplexDef_19 γ τ)⁻¹ᵀ).IsSymm := by
  obtain ⟨aux_sym_6395, h_step_16678, -⟩ := hact g γ hγ τ hτ
  obtain ⟨hCA, hBD, hAD, hCD, hDA⟩ :=
    eq_of_matrix_lem_394 (mem_of_matrix_lem_34 hγ)
  set aux_sym_8442 := matrixComplexDef_197 γ.toBlocks₁₁
  set aux_sym_7990 := matrixComplexDef_197 γ.toBlocks₁₂
  set aux_sym_2428 := matrixComplexDef_197 γ.toBlocks₂₁
  set Dc := matrixComplexDef_197 γ.toBlocks₂₂
  set Q := matrixComplexDef_19 γ τ with h_step_49587
  set τ' := matrixComplexDef_22 γ τ with h_step_6619
  have h_step_2166 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q aux_sym_6395
  have hQQ' : Q⁻¹ * Q = 1 := nonsing_inv_mul Q aux_sym_6395
  have hPQ : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, h_step_2166, transpose_one]
  have hQP : Qᵀ * Q⁻¹ᵀ = 1 := by rw [← transpose_mul, hQQ', transpose_one]
  have h_step_40429 : Qᵀ = Dcᵀ + τ * aux_sym_2428ᵀ := by
    rw [h_step_49587, matrixComplexDef_19, transpose_add, transpose_mul, hτ.1.eq, add_comm]
  have huniq : ∀ X Y : Matrix (Fin g) (Fin g) ℂ, Qᵀ * X = Y → X = Q⁻¹ᵀ * Y := by
    intro X Y hXY
    rw [← hXY, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have h_step_374 : Qᵀ * τ' = τ * aux_sym_8442ᵀ + aux_sym_7990ᵀ := by
    conv_lhs => rw [← h_step_16678.1.eq]
    rw [h_step_6619, matrixComplexDef_22, transpose_mul, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      matrixComplexDef_17, transpose_add, transpose_mul, hτ.1.eq]
  refine ⟨h_step_16678, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det Q aux_sym_6395)
  · symm
    rw [← Matrix.mul_one (Q⁻¹ᵀ)]
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h_step_374, h_step_40429]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hCA, ← hDA]
    abel
  · symm
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h_step_374, h_step_40429]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hBD, sub_eq_iff_eq_add.mp hAD, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [← h_step_40429, hQP]
  · have hC : Q * aux_sym_2428ᵀ = aux_sym_2428 * Qᵀ := by
      rw [h_step_40429, h_step_49587, matrixComplexDef_19, Matrix.add_mul, Matrix.mul_add, hCD,
        Matrix.mul_assoc]
      abel
    have hsym : aux_sym_2428ᵀ * Q⁻¹ᵀ = Q⁻¹ * aux_sym_2428 := by
      calc aux_sym_2428ᵀ * Q⁻¹ᵀ = Q⁻¹ * (Q * aux_sym_2428ᵀ) * Q⁻¹ᵀ := by
            rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        _ = Q⁻¹ * aux_sym_2428 := by rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_transpose, hsym]

private lemma complex_eq_lem_611 (u v : Fin g → ℤ) :
    (fun i => (u i : ℂ) / 2) ⬝ᵥ complexDef_594 v = ((u ⬝ᵥ v : ℤ) : ℂ) / 2 := by
  simp only [dotProduct, complexDef_594, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma complex_eq_of_matrix_lem_31 (S : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    complexDef_594 n ⬝ᵥ matrixComplexDef_197 S *ᵥ complexDef_594 n = ((n ⬝ᵥ S *ᵥ n : ℤ) : ℂ) := by
  rw [← eq_of_matrix_lem_430]
  simp [dotProduct, complexDef_594]

private lemma eq_of_matrix_lem_271 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (matrixComplexDef_197 X)ᵀ * matrixComplexDef_197 Y = matrixComplexDef_197 (Xᵀ * Y) := by
  rw [show matrixComplexDef_197 (Xᵀ * Y) = matrixComplexDef_197 Xᵀ * matrixComplexDef_197 Y from
    (Int.castRingHom ℂ).mapMatrix.map_mul _ _]
  rfl

private lemma exp_eq_lem_53 (j : ℤ) : exp (Real.pi * I * (2 * j)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by ring⟩

private lemma complex_exp_of_matrix_lem_11 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ complexDef_594 (γ.toBlocks₁₁ *ᵥ n)) +
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ complexDef_594 (γ.toBlocks₂₁ *ᵥ n)) -
        Real.pi * I * (complexDef_594 n ⬝ᵥ ((matrixComplexDef_197 γ.toBlocks₂₁)ᵀ *
          matrixComplexDef_197 γ.toBlocks₁₁) *ᵥ complexDef_594 n)) =
      exp (2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ complexDef_594 n)) := by
  have hb := mem_of_matrix_lem_34 hγ
  obtain ⟨hCA, -, -, -, -, -⟩ := of_matrix_lem_174 hb
  obtain ⟨k, hk⟩ := exists_of_matrix_lem_10 hb
  have hS : (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hCA]
  obtain ⟨k', hk'⟩ := eq_of_matrix_lem_259 hS n
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₁₁ *ᵥ n) +
      (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₂₁ *ᵥ n) -
      n ⬝ᵥ (γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁) *ᵥ n = 2 * j := by
    refine ⟨k ⬝ᵥ n - k', ?_⟩
    rw [← hCA, hk', dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, ← add_dotProduct, hk, add_dotProduct, smul_dotProduct]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [zero_dotProduct, mul_zero, Complex.exp_zero, complex_eq_lem_611,
    complex_eq_lem_611, eq_of_matrix_lem_271,
    complex_eq_of_matrix_lem_31]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_eq_lem_53 j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

private lemma complex_exp_of_matrix_lem_19 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (m : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          complexDef_594 (-(γ.toBlocks₁₂ *ᵥ m))) -
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          complexDef_594 (γ.toBlocks₂₂ *ᵥ m)) -
        Real.pi * I * (complexDef_594 m ⬝ᵥ ((matrixComplexDef_197 γ.toBlocks₂₂)ᵀ *
          matrixComplexDef_197 γ.toBlocks₁₂) *ᵥ complexDef_594 m)) =
      exp (-(2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ complexDef_594 m))) := by
  have hb := mem_of_matrix_lem_34 hγ
  obtain ⟨-, hBD, -, -, -, -⟩ := of_matrix_lem_174 hb
  obtain ⟨k, hk⟩ := eq_of_matrix_lem_370 hb
  have hS : (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hBD]
  obtain ⟨k', hk'⟩ := eq_of_matrix_lem_259 hS m
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ
      (-(γ.toBlocks₁₂ *ᵥ m)) - (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ
      (γ.toBlocks₂₂ *ᵥ m) - m ⬝ᵥ (γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂) *ᵥ m = 2 * j := by
    refine ⟨-(k ⬝ᵥ m + k'), ?_⟩
    have aux_sym_969 := congrArg (· ⬝ᵥ m) hk
    simp only [add_dotProduct, smul_dotProduct] at aux_sym_969
    rw [← hBD, hk', dotProduct_neg, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at aux_sym_969
    linear_combination (-1 : ℤ) * aux_sym_969
  rw [zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, complex_eq_lem_611,
    complex_eq_lem_611, eq_of_matrix_lem_271,
    complex_eq_of_matrix_lem_31]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_eq_lem_53 j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

theorem complex_exp_exists_of_matrix_lem (hact : matrixDetComplexDef_61) (h_step_26873 : matrixSubmoduleComplexDef_6)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    ∃ s : ℂ, ∀ z : Fin g → ℂ,
      matrixComplexExpDef_12 (matrixComplexDef_22 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((matrixComplexDef_197 γ.toBlocks₂₁)ᵀ *
          (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * matrixComplexExpDef_12 τ 0 0 z := by
  obtain ⟨h_step_16678, -, hP₁, hP₂, hQ, hN⟩ := det_eq_of_matrix_complex_lem_8 hact hγ hτ
  refine complex_eq_of_matrix_deriv_lem_2 h_step_26873 hτ 0 0 ?_
    (fun n z => exp_of_matrix_complex_lem h_step_16678.1 hP₁ hN _ _ 0
      (complex_exp_of_matrix_lem_11 hγ) n z)
    (fun m z => exp_of_matrix_complex_lem_16 hτ.1 h_step_16678.1 hP₂ hQ hN _ _ 0
      (complex_exp_of_matrix_lem_19 hγ) m z)
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2]
  have hq : Differentiable ℂ fun z : Fin g → ℂ => z ⬝ᵥ ((matrixComplexDef_197 γ.toBlocks₂₁)ᵀ *
      (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z := by
    unfold dotProduct mulVec dotProduct; fun_prop
  exact (complex_deriv_of_matrix_lem_33 2 two_pos h_step_16678 _ _ _).mul
    ((hq.const_mul _).neg.cexp)

theorem complex_exp_ne_zero_of_matrix_lem (hact : matrixDetComplexDef_61)
    (h_step_26873 : matrixSubmoduleComplexDef_6) (hnz : matrixComplexDef_61)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : Fin g → ℂ,
      matrixComplexExpDef_12 (matrixComplexDef_22 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((matrixComplexDef_19 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((matrixComplexDef_197 γ.toBlocks₂₁)ᵀ *
          (matrixComplexDef_19 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * matrixComplexExpDef_12 τ 0 0 z := by
  obtain ⟨s, hs⟩ := complex_exp_exists_of_matrix_lem hact h_step_26873 hγ hτ
  refine ⟨s, fun h0 => ?_, hs⟩
  obtain ⟨h_step_16678, h_step_32599, -⟩ := det_eq_of_matrix_complex_lem_8 hact hγ hτ
  set P := (matrixComplexDef_19 γ τ)⁻¹ᵀ
  obtain ⟨z₀, hz₀⟩ := hnz g 2 _ h_step_16678
    (aux_decl_974 2 two_pos fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i,
      aux_decl_974 2 two_pos fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i)
  have hPz : P *ᵥ (P⁻¹ *ᵥ z₀) = z₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((P.isUnit_iff_isUnit_det).1
      ((P.isUnit_iff_isUnit_det).2 h_step_32599)), one_mulVec]
  have h := hs (P⁻¹ *ᵥ z₀)
  rw [h0, zero_mul, hPz] at h
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2, complex_exp_of_matrix_lem_14 2 two_pos] at h
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, or_false] at h
  exact hz₀ h

end aux_sym_5167.aux_sym_6953
