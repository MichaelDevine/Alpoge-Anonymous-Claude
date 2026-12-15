module
public import Proofs.MatrixLinear.AbelianHeightsSumMatrix6
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticMemPart2
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma core_arithmetic_eq_lem_16184 {t x y u v w : ℂ} (h : x + y + w = u + v) :
    exp x * (exp y * t) * exp w = exp u * (t * exp v) := by
  calc exp x * (exp y * t) * exp w = t * exp (x + y + w) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = exp u * (t * exp v) := by rw [h, Complex.exp_add]; ring

abbrev matrixDetMatrixDef_22 (A : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  A.map (Int.cast : ℤ → ℂ)

private lemma matrix_linear_eq_of_matrix_lem_678 (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    matrixDef_858 (A *ᵥ n) = matrixDetMatrixDef_22 A *ᵥ matrixDef_858 n := by
  ext j
  simp [matrixDef_858, mulVec, dotProduct]

private lemma matrix_linear_eq_lem_2654 (n : Fin g → ℤ) : matrixDef_858 (-n) = -matrixDef_858 n := by
  ext j
  simp [matrixDef_858]

private lemma core_arithmetic_eq_of_matrix_lem_198 (M : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Mᵀ *ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem core_arithmetic_prop_of_matrix_lem_12 {τ' P : Matrix (Fin g) (Fin g) ℂ}
    {A C : Matrix (Fin g) (Fin g) ℤ} (hτ' : τ'.IsSymm)
    (hP : P = matrixDetMatrixDef_22 A - τ' * matrixDetMatrixDef_22 C) (hN : ((matrixDetMatrixDef_22 C)ᵀ * P).IsSymm)
    (a b α : Fin g → ℂ)
    (ha : ∀ n : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ matrixDef_858 (A *ᵥ n)) +
        2 * Real.pi * I * (b ⬝ᵥ matrixDef_858 (C *ᵥ n)) -
        Real.pi * I * (matrixDef_858 n ⬝ᵥ ((matrixDetMatrixDef_22 C)ᵀ * matrixDetMatrixDef_22 A) *ᵥ matrixDef_858 n)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ matrixDef_858 n)))
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    sumMatrixDef_6 τ' a b (P *ᵥ (z + matrixDef_858 n)) *
        exp (-(Real.pi * I * ((z + matrixDef_858 n) ⬝ᵥ ((matrixDetMatrixDef_22 C)ᵀ * P) *ᵥ (z + matrixDef_858 n)))) =
      exp (2 * Real.pi * I * (α ⬝ᵥ matrixDef_858 n)) *
        (sumMatrixDef_6 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((matrixDetMatrixDef_22 C)ᵀ * P) *ᵥ z)))) := by
  set N := (matrixDetMatrixDef_22 C)ᵀ * P with h_step_hyp_57466
  set matrixDef_726 := matrixDef_858 n
  have hsplit : P *ᵥ (z + matrixDef_726) = P *ᵥ z + τ' *ᵥ matrixDef_858 (-(C *ᵥ n)) + matrixDef_858 (A *ᵥ n) := by
    rw [matrix_linear_eq_lem_2654, matrix_linear_eq_of_matrix_lem_678, matrix_linear_eq_of_matrix_lem_678, hP]
    simp only [mulVec_add, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hsplit, matrix_linear_eq_of_matrix_lem_544, matrix_linear_eq_of_matrix_lem_770 hτ', ← ha n]
  have f1 : matrixDef_858 (-(C *ᵥ n)) ⬝ᵥ τ' *ᵥ matrixDef_858 (-(C *ᵥ n)) =
      matrixDef_726 ⬝ᵥ ((matrixDetMatrixDef_22 C)ᵀ * matrixDetMatrixDef_22 A) *ᵥ matrixDef_726 - matrixDef_726 ⬝ᵥ N *ᵥ matrixDef_726 := by
    rw [matrix_linear_eq_lem_2654, matrix_linear_eq_of_matrix_lem_678, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      core_arithmetic_eq_of_matrix_lem_198, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      show τ' * matrixDetMatrixDef_22 C = matrixDetMatrixDef_22 A - P by rw [hP]; abel, Matrix.mul_sub, sub_mulVec,
      dotProduct_sub]
  have f2 : matrixDef_858 (-(C *ᵥ n)) ⬝ᵥ (P *ᵥ z + b) = -(matrixDef_726 ⬝ᵥ N *ᵥ z) -
      b ⬝ᵥ matrixDef_858 (C *ᵥ n) := by
    rw [matrix_linear_eq_lem_2654, neg_dotProduct, dotProduct_add, h_step_hyp_57466, ← mulVec_mulVec,
      ← core_arithmetic_eq_of_matrix_lem_198, dotProduct_comm (matrixDef_858 (C *ᵥ n)) b, matrix_linear_eq_of_matrix_lem_678]
    ring
  have linear_recurrence_eq_lem_836 : (z + matrixDef_726) ⬝ᵥ N *ᵥ (z + matrixDef_726) = z ⬝ᵥ N *ᵥ z + 2 * (matrixDef_726 ⬝ᵥ N *ᵥ z) + matrixDef_726 ⬝ᵥ N *ᵥ matrixDef_726 := by
    have := matrix_linear_eq_of_matrix_lem_204 hN z matrixDef_726
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  refine core_arithmetic_eq_lem_16184 ?_
  rw [f1, f2, linear_recurrence_eq_lem_836]
  ring

private theorem core_arithmetic_prop_of_matrix_lem_138 {τ τ' P : Matrix (Fin g) (Fin g) ℂ}
    {B C D : Matrix (Fin g) (Fin g) ℤ} (hτ : τ.IsSymm) (hτ' : τ'.IsSymm)
    (hP : P * τ = τ' * matrixDetMatrixDef_22 D - matrixDetMatrixDef_22 B)
    (hQ : ((matrixDetMatrixDef_22 D)ᵀ + τ * (matrixDetMatrixDef_22 C)ᵀ) * P = 1)
    (hN : ((matrixDetMatrixDef_22 C)ᵀ * P).IsSymm) (a b β : Fin g → ℂ)
    (hb : ∀ m : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ matrixDef_858 (-(B *ᵥ m))) -
        2 * Real.pi * I * (b ⬝ᵥ matrixDef_858 (D *ᵥ m)) -
        Real.pi * I * (matrixDef_858 m ⬝ᵥ ((matrixDetMatrixDef_22 D)ᵀ * matrixDetMatrixDef_22 B) *ᵥ matrixDef_858 m)) =
      exp (-(2 * Real.pi * I * (β ⬝ᵥ matrixDef_858 m))))
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    sumMatrixDef_6 τ' a b (P *ᵥ (z + τ *ᵥ matrixDef_858 m)) *
        exp (-(Real.pi * I * ((z + τ *ᵥ matrixDef_858 m) ⬝ᵥ ((matrixDetMatrixDef_22 C)ᵀ * P) *ᵥ
          (z + τ *ᵥ matrixDef_858 m)))) =
      exp (-(Real.pi * I * (matrixDef_858 m ⬝ᵥ τ *ᵥ matrixDef_858 m)) -
          2 * Real.pi * I * (matrixDef_858 m ⬝ᵥ (z + β))) *
        (sumMatrixDef_6 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((matrixDetMatrixDef_22 C)ᵀ * P) *ᵥ z)))) := by
  set N := (matrixDetMatrixDef_22 C)ᵀ * P with h_step_hyp_57466
  set mv := matrixDef_858 m
  have hsplit : P *ᵥ (z + τ *ᵥ mv) =
      P *ᵥ z + τ' *ᵥ matrixDef_858 (D *ᵥ m) + matrixDef_858 (-(B *ᵥ m)) := by
    rw [matrix_linear_eq_lem_2654, matrix_linear_eq_of_matrix_lem_678, matrix_linear_eq_of_matrix_lem_678, mulVec_add, mulVec_mulVec, hP,
      sub_mulVec, ← mulVec_mulVec]
    abel
  rw [hsplit, matrix_linear_eq_of_matrix_lem_544, matrix_linear_eq_of_matrix_lem_770 hτ']
  have hb' := hb m
  have hQ' : (matrixDetMatrixDef_22 D)ᵀ * P + τ * (N) = 1 := by
    rw [h_step_hyp_57466, ← Matrix.mul_assoc, ← Matrix.add_mul]; exact hQ
  have artin_galois_exists_lem_954 : matrixDef_858 (D *ᵥ m) ⬝ᵥ τ' *ᵥ matrixDef_858 (D *ᵥ m) +
      (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) = mv ⬝ᵥ τ *ᵥ mv + mv ⬝ᵥ ((matrixDetMatrixDef_22 D)ᵀ * matrixDetMatrixDef_22 B) *ᵥ mv := by
    rw [matrix_linear_eq_of_matrix_lem_678, core_arithmetic_eq_of_matrix_lem_198, core_arithmetic_eq_of_matrix_lem_198, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hτ.eq, ← dotProduct_add, ← add_mulVec]
    have : (matrixDetMatrixDef_22 D)ᵀ * τ' * matrixDetMatrixDef_22 D + τ * N * τ =
        τ + (matrixDetMatrixDef_22 D)ᵀ * matrixDetMatrixDef_22 B := by
      rw [Matrix.mul_assoc _ τ', show τ' * matrixDetMatrixDef_22 D = P * τ + matrixDetMatrixDef_22 B by
        rw [hP]; abel, Matrix.mul_add, ← Matrix.mul_assoc, add_right_comm, ← Matrix.add_mul, hQ',
        Matrix.one_mul]
    rw [this, add_mulVec, dotProduct_add]
  have g2 : matrixDef_858 (D *ᵥ m) ⬝ᵥ P *ᵥ z + (τ *ᵥ mv) ⬝ᵥ N *ᵥ z = mv ⬝ᵥ z := by
    rw [matrix_linear_eq_of_matrix_lem_678, core_arithmetic_eq_of_matrix_lem_198, core_arithmetic_eq_of_matrix_lem_198, mulVec_mulVec, mulVec_mulVec,
      hτ.eq, ← dotProduct_add, ← add_mulVec, hQ', one_mulVec]
  have linear_recurrence_eq_lem_836 : (z + τ *ᵥ mv) ⬝ᵥ N *ᵥ (z + τ *ᵥ mv) =
      z ⬝ᵥ N *ᵥ z + 2 * ((τ *ᵥ mv) ⬝ᵥ N *ᵥ z) + (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) := by
    have := matrix_linear_eq_of_matrix_lem_204 hN z (τ *ᵥ mv)
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  have hu : exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ (z + β))) =
      exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ z) +
        (2 * Real.pi * I * (a ⬝ᵥ matrixDef_858 (-(B *ᵥ m))) -
          2 * Real.pi * I * (b ⬝ᵥ matrixDef_858 (D *ᵥ m)) -
          Real.pi * I * (mv ⬝ᵥ ((matrixDetMatrixDef_22 D)ᵀ * matrixDetMatrixDef_22 B) *ᵥ mv))) := by
    rw [Complex.exp_add _ (_ - _), hb', ← Complex.exp_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm mv β]
    ring
  rw [hu]
  refine core_arithmetic_eq_lem_16184 ?_
  rw [linear_recurrence_eq_lem_836, dotProduct_add, dotProduct_comm (matrixDef_858 (D *ᵥ m)) b]
  linear_combination (-(↑Real.pi * I)) * artin_galois_exists_lem_954 - 2 * ↑Real.pi * I * g2

private lemma core_arithmetic_eq_of_matrix_lem_394 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    (matrixDetMatrixDef_22 A)ᵀ * matrixDetMatrixDef_22 C = (matrixDetMatrixDef_22 C)ᵀ * matrixDetMatrixDef_22 A ∧
      (matrixDetMatrixDef_22 B)ᵀ * matrixDetMatrixDef_22 D = (matrixDetMatrixDef_22 D)ᵀ * matrixDetMatrixDef_22 B ∧
      (matrixDetMatrixDef_22 A)ᵀ * matrixDetMatrixDef_22 D - (matrixDetMatrixDef_22 C)ᵀ * matrixDetMatrixDef_22 B = 1 ∧
      matrixDetMatrixDef_22 C * (matrixDetMatrixDef_22 D)ᵀ = matrixDetMatrixDef_22 D * (matrixDetMatrixDef_22 C)ᵀ ∧
      (matrixDetMatrixDef_22 D)ᵀ * matrixDetMatrixDef_22 A - (matrixDetMatrixDef_22 B)ᵀ * matrixDetMatrixDef_22 C = 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := matrix_linear_eq_of_matrix_lem_616 h
  have h₆ := core_arithmetic_eq_of_matrix_lem_154 h
  have hc : ∀ X Y : Matrix (Fin g) (Fin g) ℤ, X = Y → matrixDetMatrixDef_22 X = matrixDetMatrixDef_22 Y :=
    fun X Y hXY => by rw [hXY]
  have hmul : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      matrixDetMatrixDef_22 (X * Y) = matrixDetMatrixDef_22 X * matrixDetMatrixDef_22 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      matrixDetMatrixDef_22 (X - Y) = matrixDetMatrixDef_22 X - matrixDetMatrixDef_22 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_sub X Y
  have matrix_linear_le_lem_796 : matrixDetMatrixDef_22 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  have matrix_linear_mem_lem_1702 : ∀ X : Matrix (Fin g) (Fin g) ℤ, matrixDetMatrixDef_22 Xᵀ = (matrixDetMatrixDef_22 X)ᵀ :=
    fun X => Matrix.transpose_map
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hc _ _ h₁; rwa [hmul, hmul, matrix_linear_mem_lem_1702, matrix_linear_mem_lem_1702] at this
  · have := hc _ _ h₂; rwa [hmul, hmul, matrix_linear_mem_lem_1702, matrix_linear_mem_lem_1702] at this
  · have := hc _ _ h₃; rwa [hsub, hmul, hmul, matrix_linear_mem_lem_1702, matrix_linear_mem_lem_1702, matrix_linear_le_lem_796] at this
  · have := hc _ _ h₅; rwa [hmul, hmul, matrix_linear_mem_lem_1702, matrix_linear_mem_lem_1702] at this
  · have := hc _ _ h₆; rwa [hsub, hmul, hmul, matrix_linear_mem_lem_1702, matrix_linear_mem_lem_1702, matrix_linear_le_lem_796] at this

theorem det_eq_of_matrix_lem_96 (hact : IsMatrixDetMemPred8)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Siegel (matrixMatrixDef_50 γ τ) ∧ IsUnit ((matrixMatrixDef_46 γ τ)⁻¹ᵀ).det ∧
      (matrixMatrixDef_46 γ τ)⁻¹ᵀ =
        matrixDetMatrixDef_22 γ.toBlocks₁₁ - matrixMatrixDef_50 γ τ * matrixDetMatrixDef_22 γ.toBlocks₂₁ ∧
      (matrixMatrixDef_46 γ τ)⁻¹ᵀ * τ =
        matrixMatrixDef_50 γ τ * matrixDetMatrixDef_22 γ.toBlocks₂₂ - matrixDetMatrixDef_22 γ.toBlocks₁₂ ∧
      ((matrixDetMatrixDef_22 γ.toBlocks₂₂)ᵀ + τ * (matrixDetMatrixDef_22 γ.toBlocks₂₁)ᵀ) *
        (matrixMatrixDef_46 γ τ)⁻¹ᵀ = 1 ∧
      ((matrixDetMatrixDef_22 γ.toBlocks₂₁)ᵀ * (matrixMatrixDef_46 γ τ)⁻¹ᵀ).IsSymm := by
  obtain ⟨diff_det_eq_of_matrix_lem_6, h_step_hyp_18876, -⟩ := hact g γ hγ τ hτ
  obtain ⟨hCA, hBD, hAD, hCD, hDA⟩ :=
    core_arithmetic_eq_of_matrix_lem_394 (core_arithmetic_mem_of_matrix_lem_42 hγ)
  set MatrixLinearNs2194 := matrixDetMatrixDef_22 γ.toBlocks₁₁
  set MatrixLinearNs2072 := matrixDetMatrixDef_22 γ.toBlocks₁₂
  set CoreArithmeticNs966 := matrixDetMatrixDef_22 γ.toBlocks₂₁
  set Dc := matrixDetMatrixDef_22 γ.toBlocks₂₂
  set Q := matrixMatrixDef_46 γ τ with h_step_hyp_55996
  set τ' := matrixMatrixDef_50 γ τ with h_step_hyp_7552
  have h_step_hyp_2524 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q diff_det_eq_of_matrix_lem_6
  have hQQ' : Q⁻¹ * Q = 1 := nonsing_inv_mul Q diff_det_eq_of_matrix_lem_6
  have hPQ : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, h_step_hyp_2524, transpose_one]
  have hQP : Qᵀ * Q⁻¹ᵀ = 1 := by rw [← transpose_mul, hQQ', transpose_one]
  have h_step_hyp_45786 : Qᵀ = Dcᵀ + τ * CoreArithmeticNs966ᵀ := by
    rw [h_step_hyp_55996, matrixMatrixDef_46, transpose_add, transpose_mul, hτ.1.eq, add_comm]
  have huniq : ∀ X Y : Matrix (Fin g) (Fin g) ℂ, Qᵀ * X = Y → X = Q⁻¹ᵀ * Y := by
    intro X Y hXY
    rw [← hXY, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have h_step_hyp_466 : Qᵀ * τ' = τ * MatrixLinearNs2194ᵀ + MatrixLinearNs2072ᵀ := by
    conv_lhs => rw [← h_step_hyp_18876.1.eq]
    rw [h_step_hyp_7552, matrixMatrixDef_50, transpose_mul, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      matrixMatrixDef_42, transpose_add, transpose_mul, hτ.1.eq]
  refine ⟨h_step_hyp_18876, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det Q diff_det_eq_of_matrix_lem_6)
  · symm
    rw [← Matrix.mul_one (Q⁻¹ᵀ)]
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h_step_hyp_466, h_step_hyp_45786]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hCA, ← hDA]
    abel
  · symm
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h_step_hyp_466, h_step_hyp_45786]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hBD, sub_eq_iff_eq_add.mp hAD, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [← h_step_hyp_45786, hQP]
  · have hC : Q * CoreArithmeticNs966ᵀ = CoreArithmeticNs966 * Qᵀ := by
      rw [h_step_hyp_45786, h_step_hyp_55996, matrixMatrixDef_46, Matrix.add_mul, Matrix.mul_add, hCD,
        Matrix.mul_assoc]
      abel
    have hsym : CoreArithmeticNs966ᵀ * Q⁻¹ᵀ = Q⁻¹ * CoreArithmeticNs966 := by
      calc CoreArithmeticNs966ᵀ * Q⁻¹ᵀ = Q⁻¹ * (Q * CoreArithmeticNs966ᵀ) * Q⁻¹ᵀ := by
            rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        _ = Q⁻¹ * CoreArithmeticNs966 := by rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_transpose, hsym]

private lemma core_arithmetic_eq_lem_20768 (u v : Fin g → ℤ) :
    (fun i => (u i : ℂ) / 2) ⬝ᵥ matrixDef_858 v = ((u ⬝ᵥ v : ℤ) : ℂ) / 2 := by
  simp only [dotProduct, matrixDef_858, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma core_arithmetic_eq_of_matrix_lem_240 (S : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    matrixDef_858 n ⬝ᵥ matrixDetMatrixDef_22 S *ᵥ matrixDef_858 n = ((n ⬝ᵥ S *ᵥ n : ℤ) : ℂ) := by
  rw [← matrix_linear_eq_of_matrix_lem_678]
  simp [dotProduct, matrixDef_858]

private lemma core_arithmetic_eq_of_matrix_lem_264 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (matrixDetMatrixDef_22 X)ᵀ * matrixDetMatrixDef_22 Y = matrixDetMatrixDef_22 (Xᵀ * Y) := by
  rw [show matrixDetMatrixDef_22 (Xᵀ * Y) = matrixDetMatrixDef_22 Xᵀ * matrixDetMatrixDef_22 Y from
    (Int.castRingHom ℂ).mapMatrix.map_mul _ _]
  rfl

private lemma matrix_mem_lem_122 (j : ℤ) : exp (Real.pi * I * (2 * j)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by ring⟩

private lemma core_arithmetic_eq_of_matrix_lem_172 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ matrixDef_858 (γ.toBlocks₁₁ *ᵥ n)) +
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ matrixDef_858 (γ.toBlocks₂₁ *ᵥ n)) -
        Real.pi * I * (matrixDef_858 n ⬝ᵥ ((matrixDetMatrixDef_22 γ.toBlocks₂₁)ᵀ *
          matrixDetMatrixDef_22 γ.toBlocks₁₁) *ᵥ matrixDef_858 n)) =
      exp (2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ matrixDef_858 n)) := by
  have hb := core_arithmetic_mem_of_matrix_lem_42 hγ
  obtain ⟨hCA, -, -, -, -, -⟩ := matrix_linear_eq_of_matrix_lem_616 hb
  obtain ⟨k, hk⟩ := core_arithmetic_eq_of_matrix_lem_676 hb
  have hS : (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hCA]
  obtain ⟨k', hk'⟩ := core_arithmetic_eq_of_matrix_lem_244 hS n
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₁₁ *ᵥ n) +
      (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₂₁ *ᵥ n) -
      n ⬝ᵥ (γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁) *ᵥ n = 2 * j := by
    refine ⟨k ⬝ᵥ n - k', ?_⟩
    rw [← hCA, hk', dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, ← add_dotProduct, hk, add_dotProduct, smul_dotProduct]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [zero_dotProduct, mul_zero, Complex.exp_zero, core_arithmetic_eq_lem_20768,
    core_arithmetic_eq_lem_20768, core_arithmetic_eq_of_matrix_lem_264,
    core_arithmetic_eq_of_matrix_lem_240]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← matrix_mem_lem_122 j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

private lemma core_arithmetic_eq_of_matrix_lem_382 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (m : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          matrixDef_858 (-(γ.toBlocks₁₂ *ᵥ m))) -
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          matrixDef_858 (γ.toBlocks₂₂ *ᵥ m)) -
        Real.pi * I * (matrixDef_858 m ⬝ᵥ ((matrixDetMatrixDef_22 γ.toBlocks₂₂)ᵀ *
          matrixDetMatrixDef_22 γ.toBlocks₁₂) *ᵥ matrixDef_858 m)) =
      exp (-(2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ matrixDef_858 m))) := by
  have hb := core_arithmetic_mem_of_matrix_lem_42 hγ
  obtain ⟨-, hBD, -, -, -, -⟩ := matrix_linear_eq_of_matrix_lem_616 hb
  obtain ⟨k, hk⟩ := core_arithmetic_eq_of_matrix_lem_370 hb
  have hS : (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hBD]
  obtain ⟨k', hk'⟩ := core_arithmetic_eq_of_matrix_lem_244 hS m
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ
      (-(γ.toBlocks₁₂ *ᵥ m)) - (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ
      (γ.toBlocks₂₂ *ᵥ m) - m ⬝ᵥ (γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂) *ᵥ m = 2 * j := by
    refine ⟨-(k ⬝ᵥ m + k'), ?_⟩
    have core_arithmetic_eq_lem_1694 := congrArg (· ⬝ᵥ m) hk
    simp only [add_dotProduct, smul_dotProduct] at core_arithmetic_eq_lem_1694
    rw [← hBD, hk', dotProduct_neg, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at core_arithmetic_eq_lem_1694
    linear_combination (-1 : ℤ) * core_arithmetic_eq_lem_1694
  rw [zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, core_arithmetic_eq_lem_20768,
    core_arithmetic_eq_lem_20768, core_arithmetic_eq_of_matrix_lem_264,
    core_arithmetic_eq_of_matrix_lem_240]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← matrix_mem_lem_122 j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

theorem core_arithmetic_eq_of_matrix_lem_322 (hact : IsMatrixDetMemPred8) (h_mem_hyp_2074 : IsSubmoduleMatrixLtPred)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ s : ℂ, ∀ z : Fin g → ℂ,
      sumMatrixDef_6 (matrixMatrixDef_50 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((matrixDetMatrixDef_22 γ.toBlocks₂₁)ᵀ *
          (matrixMatrixDef_46 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * sumMatrixDef_6 τ 0 0 z := by
  obtain ⟨h_step_hyp_18876, -, hP₁, hP₂, hQ, hN⟩ := det_eq_of_matrix_lem_96 hact hγ hτ
  refine matrix_linear_eq_of_diff_matrix_lem h_mem_hyp_2074 hτ 0 0 ?_
    (fun n z => core_arithmetic_prop_of_matrix_lem_12 h_step_hyp_18876.1 hP₁ hN _ _ 0
      (core_arithmetic_eq_of_matrix_lem_172 hγ) n z)
    (fun m z => core_arithmetic_prop_of_matrix_lem_138 hτ.1 h_step_hyp_18876.1 hP₂ hQ hN _ _ 0
      (core_arithmetic_eq_of_matrix_lem_382 hγ) m z)
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2]
  have hq : Differentiable ℂ fun z : Fin g → ℂ => z ⬝ᵥ ((matrixDetMatrixDef_22 γ.toBlocks₂₁)ᵀ *
      (matrixMatrixDef_46 γ τ)⁻¹ᵀ) *ᵥ z := by
    unfold dotProduct mulVec dotProduct; fun_prop
  exact (diff_eq_of_matrix_lem_28 2 two_pos h_step_hyp_18876 _ _ _).mul
    ((hq.const_mul _).neg.cexp)

theorem core_arithmetic_eq_of_matrix_lem_564 (hact : IsMatrixDetMemPred8)
    (h_mem_hyp_2074 : IsSubmoduleMatrixLtPred) (hnz : IsMatrixExistsPred62)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : Fin g → ℂ,
      sumMatrixDef_6 (matrixMatrixDef_50 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((matrixDetMatrixDef_22 γ.toBlocks₂₁)ᵀ *
          (matrixMatrixDef_46 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * sumMatrixDef_6 τ 0 0 z := by
  obtain ⟨s, hs⟩ := core_arithmetic_eq_of_matrix_lem_322 hact h_mem_hyp_2074 hγ hτ
  refine ⟨s, fun h0 => ?_, hs⟩
  obtain ⟨h_step_hyp_18876, h_val_hyp_196, -⟩ := det_eq_of_matrix_lem_96 hact hγ hτ
  set P := (matrixMatrixDef_46 γ τ)⁻¹ᵀ
  obtain ⟨z₀, hz₀⟩ := hnz g 2 _ h_step_hyp_18876
    (polynomialRingsDef_1170 2 two_pos fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i,
      polynomialRingsDef_1170 2 two_pos fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i)
  have hPz : P *ᵥ (P⁻¹ *ᵥ z₀) = z₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((P.isUnit_iff_isUnit_det).1
      ((P.isUnit_iff_isUnit_det).2 h_val_hyp_196)), one_mulVec]
  have h := hs (P⁻¹ *ᵥ z₀)
  rw [h0, zero_mul, hPz] at h
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2, matrix_linear_eq_of_matrix_lem_314 2 two_pos] at h
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, or_false] at h
  exact hz₀ h

end Arithmetic2.AbelianHeights
