module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma core_arithmetic_eq_of_matrix_lem_724 {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma core_arithmetic_eq_of_matrix_lem_610 {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma core_arithmetic_eq_of_matrix_lem (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma matrix_linear_eq_lem_72 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma matrix_lt_lem_2 : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma core_arithmetic_mem_of_matrix_lem_36 (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (h_step_hyp_40716 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (h_step_hyp_34356 : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = matrixMatrixDef_20 (fromBlocks T (-Q) (-S) P) τ := by
  set CoreArithmeticNs3006 := P.map (Int.cast : ℤ → ℂ) with hPc
  set IsAbsExistsPred382 := Q.map (Int.cast : ℤ → ℂ) with matrix_linear_eq_lem_12664
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set sumDef_210 := T.map (Int.cast : ℤ → ℂ) with h_mem_hyp_1064
  have h_eq_hyp_2992 : Rᵀ = Scᵀ * τ' + sumDef_210ᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : sumDef_210ᵀ * Sc = Scᵀ * sumDef_210 := by
    rw [h_eq_hyp_2992, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (CoreArithmeticNs3006 - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h_step_hyp_40716
    rw [mul_sub, ← Matrix.mul_assoc, h_step_hyp_40716, sub_sub_cancel]
  have h3 : τ' * (CoreArithmeticNs3006 - Sc * τ) = sumDef_210 * τ - IsAbsExistsPred382 := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq h_step_hyp_34356.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : sumDef_210ᵀ * CoreArithmeticNs3006 - Scᵀ * IsAbsExistsPred382 = 1 := by
    calc sumDef_210ᵀ * CoreArithmeticNs3006 - Scᵀ * IsAbsExistsPred382 = Scᵀ * (sumDef_210 * τ - IsAbsExistsPred382) + sumDef_210ᵀ * (CoreArithmeticNs3006 - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc sumDef_210ᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (CoreArithmeticNs3006 - Sc * τ) := by rw [← h3, h_eq_hyp_2992, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have h_eq_hyp_1048 : CoreArithmeticNs3006ᵀ * sumDef_210 - IsAbsExistsPred382ᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (CoreArithmeticNs3006 - Sc * τ)ᵀ * (sumDef_210 * τ - IsAbsExistsPred382) = (sumDef_210 * τ - IsAbsExistsPred382)ᵀ * (CoreArithmeticNs3006 - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have matrix_linear_eq_lem_5150 : (CoreArithmeticNs3006 - Sc * τ)ᵀ * (sumDef_210 * τ - IsAbsExistsPred382) - (sumDef_210 * τ - IsAbsExistsPred382)ᵀ * (CoreArithmeticNs3006 - Sc * τ) =
      (IsAbsExistsPred382ᵀ * CoreArithmeticNs3006 - CoreArithmeticNs3006ᵀ * IsAbsExistsPred382) + (CoreArithmeticNs3006ᵀ * sumDef_210 - IsAbsExistsPred382ᵀ * Sc - 1) * τ - τ * (sumDef_210ᵀ * CoreArithmeticNs3006 - Scᵀ * IsAbsExistsPred382 - 1) -
        τ * (Scᵀ * sumDef_210 - sumDef_210ᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, h_eq_hyp_1048, h1] at matrix_linear_eq_lem_5150
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at matrix_linear_eq_lem_5150
  rw [eq_comm, sub_eq_zero] at matrix_linear_eq_lem_5150
  have matrix_linear_mem_lem_1776 : Tᵀ * S = Sᵀ * T := core_arithmetic_eq_of_matrix_lem_610 (by
    rw [core_arithmetic_eq_of_matrix_lem, core_arithmetic_eq_of_matrix_lem, transpose_map, transpose_map]; exact h1)
  have polynomialRingsDef_754 : Tᵀ * P - Sᵀ * Q = 1 := core_arithmetic_eq_of_matrix_lem_610 (by
    rw [matrix_linear_eq_lem_72, core_arithmetic_eq_of_matrix_lem, core_arithmetic_eq_of_matrix_lem, transpose_map, transpose_map, matrix_lt_lem_2]; exact h4)
  have h_step_hyp_15942 : Qᵀ * P = Pᵀ * Q := core_arithmetic_eq_of_matrix_lem_610 (by
    rw [core_arithmetic_eq_of_matrix_lem, core_arithmetic_eq_of_matrix_lem, transpose_map, transpose_map]; exact matrix_linear_eq_lem_5150)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [transpose_neg, matrix_linear_mem_lem_1776]
  · simp [transpose_neg, h_step_hyp_15942]
  · simpa [transpose_neg] using polynomialRingsDef_754
  · have hXR : (CoreArithmeticNs3006 - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [matrixMatrixDef_20, matrixMatrixDef_60, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← matrix_linear_eq_lem_12664, ← h_mem_hyp_1064, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma core_arithmetic_eq_lem_5656 (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma core_arithmetic_eq_lem_852 (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma core_arithmetic_eq_lem_6472 (p r : Fin g → ℤ) :
    (fun j => (((p - r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) - fun j => (r j : ℂ) := by
  ext; simp

private lemma core_arithmetic_eq_lem_20106 (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma matrix_eq_zero_lem_116 : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma matrix_eq_zero_lem_266 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixMatrixDef_236 τ 0 0 = 0 := by
  rw [matrixMatrixDef_236, matrix_eq_zero_lem_116, mulVec_zero, add_zero]

private lemma core_arithmetic_eq_of_matrix_lem_88 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    matrixMatrixDef_236 τ (p + r) (q + s) = matrixMatrixDef_236 τ p q + matrixMatrixDef_236 τ r s := by
  simp only [matrixMatrixDef_236, core_arithmetic_eq_lem_5656, mulVec_add]
  abel

private lemma core_arithmetic_eq_of_matrix_lem_582 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    matrixMatrixDef_236 τ (p - r) (q - s) = matrixMatrixDef_236 τ p q - matrixMatrixDef_236 τ r s := by
  simp only [matrixMatrixDef_236, core_arithmetic_eq_lem_6472, mulVec_sub]
  abel

private lemma core_arithmetic_eq_of_matrix_lem_24 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    matrixMatrixDef_236 τ (k • p) (k • q) = (k : ℂ) • matrixMatrixDef_236 τ p q := by
  simp only [matrixMatrixDef_236, core_arithmetic_eq_lem_852, mulVec_smul, smul_add]

private lemma core_arithmetic_eq_of_matrix_lem_490 {N M : ℕ} (hM : 0 < M) (τ τ' R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ)
    (h_exists_hyp_262 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ polynomialRingsDef_88 τ M p q + b = polynomialRingsDef_88 τ' M p q + (N : ℂ) • matrixMatrixDef_236 τ' p' q')
    (p q : Fin g → ℤ) : ∃ p'' q'' : Fin g → ℤ, R *ᵥ matrixMatrixDef_236 τ p q =
      matrixMatrixDef_236 τ' (p + ((M : ℤ) * N) • p'') (q + ((M : ℤ) * N) • q'') := by
  obtain ⟨p0, q0, h0⟩ := h_exists_hyp_262 0 0
  have hb : b = (N : ℂ) • matrixMatrixDef_236 τ' p0 q0 := by
    rwa [polynomialRingsDef_88, polynomialRingsDef_88, matrix_eq_zero_lem_266, matrix_eq_zero_lem_266, smul_zero, mulVec_zero,
      zero_add, zero_add] at h0
  obtain ⟨p', q', h⟩ := h_exists_hyp_262 p q
  refine ⟨p' - p0, q' - q0, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [polynomialRingsDef_88, mulVec_smul, hb] at h
  have h' : (M : ℂ)⁻¹ • (R *ᵥ matrixMatrixDef_236 τ p q) = (M : ℂ)⁻¹ • matrixMatrixDef_236 τ' p q +
      (N : ℂ) • (matrixMatrixDef_236 τ' p' q' - matrixMatrixDef_236 τ' p0 q0) := by
    rw [eq_sub_of_add_eq h, smul_sub]
    abel
  have h'' := congrArg (fun v => (M : ℂ) • v) h'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul] at h''
  rw [h'', core_arithmetic_eq_of_matrix_lem_88, core_arithmetic_eq_of_matrix_lem_24, core_arithmetic_eq_of_matrix_lem_582]
  push_cast
  rfl

private def matrixDef_618 (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma core_arithmetic_eq_lem_17710 (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrixDef_618 v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrixDef_618]

private lemma matrix_eq_lem_278 {N M : ℕ} (hM : 0 < M)
    (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ)
    (h_exists_hyp_262 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ polynomialRingsDef_88 τ M p q + b = polynomialRingsDef_88 τ' M p q + (N : ℂ) • matrixMatrixDef_236 τ' p' q') :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, CoreArithmeticNs3394 (M * N) (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose sum_le_lem_864 matrixMatrixDef_222 hf using core_arithmetic_eq_of_matrix_lem_490 hM τ τ' R b h_exists_hyp_262
  set k : ℤ := (M : ℤ) * N with hk
  refine ⟨matrixDef_618 fun j => Pi.single j 1 + k • sum_le_lem_864 (Pi.single j 1) 0,
    matrixDef_618 fun j => 0 + k • matrixMatrixDef_222 (Pi.single j 1) 0,
    matrixDef_618 fun j => 0 + k • sum_le_lem_864 0 (Pi.single j 1),
    matrixDef_618 fun j => Pi.single j 1 + k • matrixMatrixDef_222 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · have hdvd : ((M * N : ℕ) : ℤ) = k := by rw [hk]; push_cast; rfl
    intro i j
    rw [hdvd]
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrixDef_618, Pi.single_apply,     one_apply, fromBlocks, Matrix.sub_apply]
  · refine core_arithmetic_eq_of_matrix_lem_724 fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, core_arithmetic_eq_lem_17710,
      core_arithmetic_eq_lem_17710]
    have := hf (Pi.single j 1) 0
    unfold matrixMatrixDef_236 at this
    rw [core_arithmetic_eq_lem_20106, matrix_eq_zero_lem_116, add_zero] at this
    exact this
  · refine core_arithmetic_eq_of_matrix_lem_724 fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, core_arithmetic_eq_lem_17710, core_arithmetic_eq_lem_17710]
    have := hf 0 (Pi.single j 1)
    unfold matrixMatrixDef_236 at this
    rw [core_arithmetic_eq_lem_20106, matrix_eq_zero_lem_116, mulVec_zero, zero_add] at this
    exact this

private lemma core_arithmetic_eq_of_matrix_lem_696 (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma core_arithmetic_eq_of_matrix_lem_850 (hq : IsMatrixEqPred70) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : CoreArithmeticNs3768 g N) :
    matrixDef_362 N τ (z + (N : ℂ) • matrixMatrixDef_236 τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * matrixDef_362 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [core_arithmetic_eq_of_matrix_lem_24, Int.cast_natCast, core_arithmetic_eq_lem_852, core_arithmetic_eq_lem_852, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have artin_galois_eq_lem_6348 : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have core_arithmetic_eq_of_matrix_lem_356 : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [artin_galois_eq_lem_6348, core_arithmetic_eq_of_matrix_lem_356, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma core_arithmetic_eq_zero_lem_746 {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma core_arithmetic_eq_of_matrix_lem_872 (hq : IsMatrixEqPred70) (hnz : IsMatrixNeZeroPred4) {N : ℕ}
    (hN : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : Siegel τ) (hτ' : Siegel τ')
    (hF : ∀ z, matrixMatrixDef_128 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • matrixMatrixDef_128 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ matrixMatrixDef_236 τ p q = matrixMatrixDef_236 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ matrixMatrixDef_236 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have val_fld_4070 : N ≠ 0 := hN.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast val_fld_4070
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set h_step_hyp_28608 : Fin g → ℂ := fun j => (p' j : ℂ) with h_cont_hyp_62
  set lam : Fin g → ℂ := (N : ℂ) • matrixMatrixDef_236 τ p q with val_fld_4140
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (h_step_hyp_28608 ⬝ᵥ τ' *ᵥ h_step_hyp_28608))) - 2 * Real.pi * I * ((N : ℂ) * (h_step_hyp_28608 ⬝ᵥ w))
  have core_arithmetic_prop_lem_2390 : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hN2 hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have h_step_hyp_27298 : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • matrixMatrixDef_236 τ' p' q' := by
      rw [mulVec_add, val_fld_4140, mulVec_smul, hl]
      abel
    simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [h_step_hyp_27298, core_arithmetic_eq_of_matrix_lem_850 hq val_fld_4070 τ' hτ'.1, e2, val_fld_4140, core_arithmetic_eq_of_matrix_lem_850 hq val_fld_4070 τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', val_fld_4140, hpc, h_cont_hyp_62]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have core_arithmetic_prop_lem_2588 : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (h_step_hyp_28608 ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ h_step_hyp_28608)) = 0 := by
    intro v
    have h := core_arithmetic_eq_zero_lem_746 fun t => by rw [← core_arithmetic_prop_lem_2588 v t]; exact core_arithmetic_prop_lem_2390 (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (h_step_hyp_28608 ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have h_prod_ne_zero_hyp_6 : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ h_step_hyp_28608) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [val_fld_4140, mulVec_smul] at h_prod_ne_zero_hyp_6
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun h_prod_ne_zero_hyp_6 j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ matrixMatrixDef_236 τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ h_step_hyp_28608) j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp

theorem core_arithmetic_eq_lem_4920 : IsPolynomialRingsEqPred1654 := by
  intro hq hnz hfac g M τ τ' R b hM _ hτ hτ' h_step_hyp_2004 h_exists_hyp_262
  obtain ⟨A, l, c0, hF⟩ := hfac g τ τ' R b hτ hτ' h_step_hyp_2004
  obtain ⟨P, Q, S, T, hcong, h_step_hyp_34356, hR⟩ := matrix_eq_lem_278 hM τ τ' R b h_exists_hyp_262
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (A + Aᵀ) with h_step_hyp_21066
  have h_step_hyp_720 : B.IsSymm := by
    rw [IsSymm, h_step_hyp_21066, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have matrixLinearDef_1242 := core_arithmetic_eq_of_matrix_lem_872 hq hnz two_pos (dvd_refl 2) hτ hτ' hF
  have h_step_hyp_30562 : ∀ j, matrixMatrixDef_236 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [matrixMatrixDef_236, core_arithmetic_eq_lem_20106, matrix_eq_zero_lem_116, add_zero]
  have h_step_hyp_28422 : ∀ j, matrixMatrixDef_236 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [matrixMatrixDef_236, core_arithmetic_eq_lem_20106, matrix_eq_zero_lem_116, mulVec_zero, zero_add]
  have h_step_hyp_40716 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine core_arithmetic_eq_of_matrix_lem_724 fun j => ?_
    have h := matrixLinearDef_1242 (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [h_step_hyp_30562, mulVec_mulVec, h_step_hyp_34356, add_mulVec, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_696,
        core_arithmetic_eq_of_matrix_lem_696]
      rfl)
    rw [h_step_hyp_30562, mulVec_mulVec, core_arithmetic_eq_lem_20106] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_696]
  have hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine core_arithmetic_eq_of_matrix_lem_724 fun j => ?_
    have h := matrixLinearDef_1242 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [h_step_hyp_28422, hR, add_mulVec, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_696, core_arithmetic_eq_of_matrix_lem_696]
      rfl)
    rw [h_step_hyp_28422, matrix_eq_zero_lem_116, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_696]
  obtain ⟨h_step_hyp_15918, hact⟩ :=
    core_arithmetic_mem_of_matrix_lem_36 τ τ' R B P Q S T hτ.1 hτ'.1 h_step_hyp_720 hBS h_step_hyp_40716 h_step_hyp_34356 hR
  exact ⟨_, h_step_hyp_15918, hcong, hact⟩

end Arithmetic2.AbelianHeights


