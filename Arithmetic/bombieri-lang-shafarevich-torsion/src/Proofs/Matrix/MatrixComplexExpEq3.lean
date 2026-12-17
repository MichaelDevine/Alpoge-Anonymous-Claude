module
public import Proofs.MvPolynomial.MvpolyMatrixComplex52

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma eq_of_matrix_complex_lem_247 {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma eq_of_matrix_complex_lem_209 {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma eq_of_matrix_lem_2 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma aux_eq_lem_103 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma matrix_eq_lem_6 : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma eq_of_matrix_complex_lem_189 (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (h_step_35973 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (h_step_30274 : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = matrixComplexDef_3 (fromBlocks T (-Q) (-S) P) τ := by
  set aux_sym_8100 := P.map (Int.cast : ℤ → ℂ) with hPc
  set aux_sym_10966 := Q.map (Int.cast : ℤ → ℂ) with aux_sym_9943
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set aux_sym_3296 := T.map (Int.cast : ℤ → ℂ) with h_step_13241
  have h_step_17170 : Rᵀ = Scᵀ * τ' + aux_sym_3296ᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : aux_sym_3296ᵀ * Sc = Scᵀ * aux_sym_3296 := by
    rw [h_step_17170, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (aux_sym_8100 - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h_step_35973
    rw [mul_sub, ← Matrix.mul_assoc, h_step_35973, sub_sub_cancel]
  have h3 : τ' * (aux_sym_8100 - Sc * τ) = aux_sym_3296 * τ - aux_sym_10966 := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq h_step_30274.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : aux_sym_3296ᵀ * aux_sym_8100 - Scᵀ * aux_sym_10966 = 1 := by
    calc aux_sym_3296ᵀ * aux_sym_8100 - Scᵀ * aux_sym_10966 = Scᵀ * (aux_sym_3296 * τ - aux_sym_10966) + aux_sym_3296ᵀ * (aux_sym_8100 - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc aux_sym_3296ᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (aux_sym_8100 - Sc * τ) := by rw [← h3, h_step_17170, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have h_step_6129 : aux_sym_8100ᵀ * aux_sym_3296 - aux_sym_10966ᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (aux_sym_8100 - Sc * τ)ᵀ * (aux_sym_3296 * τ - aux_sym_10966) = (aux_sym_3296 * τ - aux_sym_10966)ᵀ * (aux_sym_8100 - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have aux_sym_4200 : (aux_sym_8100 - Sc * τ)ᵀ * (aux_sym_3296 * τ - aux_sym_10966) - (aux_sym_3296 * τ - aux_sym_10966)ᵀ * (aux_sym_8100 - Sc * τ) =
      (aux_sym_10966ᵀ * aux_sym_8100 - aux_sym_8100ᵀ * aux_sym_10966) + (aux_sym_8100ᵀ * aux_sym_3296 - aux_sym_10966ᵀ * Sc - 1) * τ - τ * (aux_sym_3296ᵀ * aux_sym_8100 - Scᵀ * aux_sym_10966 - 1) -
        τ * (Scᵀ * aux_sym_3296 - aux_sym_3296ᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, h_step_6129, h1] at aux_sym_4200
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at aux_sym_4200
  rw [eq_comm, sub_eq_zero] at aux_sym_4200
  have aux_sym_7014 : Tᵀ * S = Sᵀ * T := eq_of_matrix_complex_lem_209 (by
    rw [eq_of_matrix_lem_2, eq_of_matrix_lem_2, transpose_map, transpose_map]; exact h1)
  have aux_sym_6603 : Tᵀ * P - Sᵀ * Q = 1 := eq_of_matrix_complex_lem_209 (by
    rw [aux_eq_lem_103, eq_of_matrix_lem_2, eq_of_matrix_lem_2, transpose_map, transpose_map, matrix_eq_lem_6]; exact h4)
  have h_step_14060 : Qᵀ * P = Pᵀ * Q := eq_of_matrix_complex_lem_209 (by
    rw [eq_of_matrix_lem_2, eq_of_matrix_lem_2, transpose_map, transpose_map]; exact aux_sym_4200)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [transpose_neg, aux_sym_7014]
  · simp [transpose_neg, h_step_14060]
  · simpa [transpose_neg] using aux_sym_6603
  · have hXR : (aux_sym_8100 - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [matrixComplexDef_3, matrixComplexDef_27, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← aux_sym_9943, ← h_step_13241, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma complex_eq_lem_178 (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma complex_eq_lem_27 (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma complex_eq_lem_209 (p r : Fin g → ℤ) :
    (fun j => (((p - r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) - fun j => (r j : ℂ) := by
  ext; simp

private lemma aux_sym_8650 (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma aux_sym_4664 : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma eq_zero_of_matrix_complex_lem_33 (τ : Matrix (Fin g) (Fin g) ℂ) : aux_sym_8733 τ 0 0 = 0 := by
  rw [aux_sym_8733, aux_sym_4664, mulVec_zero, add_zero]

private lemma eq_of_complex_lem_104 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    aux_sym_8733 τ (p + r) (q + s) = aux_sym_8733 τ p q + aux_sym_8733 τ r s := by
  simp only [aux_sym_8733, complex_eq_lem_178, mulVec_add]
  abel

private lemma eq_of_complex_lem_710 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    aux_sym_8733 τ (p - r) (q - s) = aux_sym_8733 τ p q - aux_sym_8733 τ r s := by
  simp only [aux_sym_8733, complex_eq_lem_209, mulVec_sub]
  abel

private lemma complex_eq_of_matrix_lem_5 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    aux_sym_8733 τ (k • p) (k • q) = (k : ℂ) • aux_sym_8733 τ p q := by
  simp only [aux_sym_8733, complex_eq_lem_27, mulVec_smul, smul_add]

private lemma exists_of_matrix_complex_lem_12 {N M : ℕ} (hM : 0 < M) (τ τ' R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ)
    (h_step_30331 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ aux_sym_728 τ M p q + b = aux_sym_728 τ' M p q + (N : ℂ) • aux_sym_8733 τ' p' q')
    (p q : Fin g → ℤ) : ∃ p'' q'' : Fin g → ℤ, R *ᵥ aux_sym_8733 τ p q =
      aux_sym_8733 τ' (p + ((M : ℤ) * N) • p'') (q + ((M : ℤ) * N) • q'') := by
  obtain ⟨p0, q0, h0⟩ := h_step_30331 0 0
  have hb : b = (N : ℂ) • aux_sym_8733 τ' p0 q0 := by
    rwa [aux_sym_728, aux_sym_728, eq_zero_of_matrix_complex_lem_33, eq_zero_of_matrix_complex_lem_33, smul_zero, mulVec_zero,
      zero_add, zero_add] at h0
  obtain ⟨p', q', h⟩ := h_step_30331 p q
  refine ⟨p' - p0, q' - q0, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [aux_sym_728, mulVec_smul, hb] at h
  have h' : (M : ℂ)⁻¹ • (R *ᵥ aux_sym_8733 τ p q) = (M : ℂ)⁻¹ • aux_sym_8733 τ' p q +
      (N : ℂ) • (aux_sym_8733 τ' p' q' - aux_sym_8733 τ' p0 q0) := by
    rw [eq_sub_of_add_eq h, smul_sub]
    abel
  have h'' := congrArg (fun v => (M : ℂ) • v) h'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul] at h''
  rw [h'', eq_of_complex_lem_104, complex_eq_of_matrix_lem_5, eq_of_complex_lem_710]
  push_cast
  rfl

private def matrixDef_233 (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma complex_eq_lem_517 (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrixDef_233 v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrixDef_233]

private lemma matrix_complex_eq_lem_3 {N M : ℕ} (hM : 0 < M)
    (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ)
    (h_step_30331 : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ aux_sym_728 τ M p q + b = aux_sym_728 τ' M p q + (N : ℂ) • aux_sym_8733 τ' p' q') :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, AuxNs5772 (M * N) (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose aux_sym_6313 aux_sym_8277 hf using exists_of_matrix_complex_lem_12 hM τ τ' R b h_step_30331
  set k : ℤ := (M : ℤ) * N with hk
  refine ⟨matrixDef_233 fun j => Pi.single j 1 + k • aux_sym_6313 (Pi.single j 1) 0,
    matrixDef_233 fun j => 0 + k • aux_sym_8277 (Pi.single j 1) 0,
    matrixDef_233 fun j => 0 + k • aux_sym_6313 0 (Pi.single j 1),
    matrixDef_233 fun j => Pi.single j 1 + k • aux_sym_8277 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · have hdvd : ((M * N : ℕ) : ℤ) = k := by rw [hk]; push_cast; rfl
    intro i j
    rw [hdvd]
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrixDef_233, Pi.single_apply,     one_apply, fromBlocks, Matrix.sub_apply]
  · refine eq_of_matrix_complex_lem_247 fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, complex_eq_lem_517,
      complex_eq_lem_517]
    have := hf (Pi.single j 1) 0
    unfold aux_sym_8733 at this
    rw [aux_sym_8650, aux_sym_4664, add_zero] at this
    exact this
  · refine eq_of_matrix_complex_lem_247 fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, complex_eq_lem_517, complex_eq_lem_517]
    have := hf 0 (Pi.single j 1)
    unfold aux_sym_8733 at this
    rw [aux_sym_8650, aux_sym_4664, mulVec_zero, zero_add] at this
    exact this

private lemma complex_eq_of_matrix_lem_74 (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma complex_exp_of_matrix_lem_34 (hq : matrixComplexExpDef_31) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : aux_sym_10374 g N) :
    aux_sym_3667 N τ (z + (N : ℂ) • aux_sym_8733 τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * aux_sym_3667 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [complex_eq_of_matrix_lem_5, Int.cast_natCast, complex_eq_lem_27, complex_eq_lem_27, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have aux_sym_6793 : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have aux_sym_4295 : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [aux_sym_6793, aux_sym_4295, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma eq_zero_of_complex_exp_lem_2 {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma complex_of_matrix_exp_lem (hq : matrixComplexExpDef_31) (hnz : matrixComplexDef_55) {N : ℕ}
    (hN : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : AuxNs1421 τ) (hτ' : AuxNs1421 τ')
    (hF : ∀ z, matrixComplexDef_77 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • matrixComplexDef_77 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ aux_sym_8733 τ p q = aux_sym_8733 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ aux_sym_8733 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have aux_sym_6804 : N ≠ 0 := hN.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast aux_sym_6804
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set h_step_25282 : Fin g → ℂ := fun j => (p' j : ℂ) with h_step_10880
  set lam : Fin g → ℂ := (N : ℂ) • aux_sym_8733 τ p q with aux_sym_6910
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (h_step_25282 ⬝ᵥ τ' *ᵥ h_step_25282))) - 2 * Real.pi * I * ((N : ℂ) * (h_step_25282 ⬝ᵥ w))
  have aux_sym_6716 : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hN2 hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have h_step_24145 : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • aux_sym_8733 τ' p' q' := by
      rw [mulVec_add, aux_sym_6910, mulVec_smul, hl]
      abel
    simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [h_step_24145, complex_exp_of_matrix_lem_34 hq aux_sym_6804 τ' hτ'.1, e2, aux_sym_6910, complex_exp_of_matrix_lem_34 hq aux_sym_6804 τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', aux_sym_6910, hpc, h_step_10880]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have aux_sym_7381 : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (h_step_25282 ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ h_step_25282)) = 0 := by
    intro v
    have h := eq_zero_of_complex_exp_lem_2 fun t => by rw [← aux_sym_7381 v t]; exact aux_sym_6716 (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (h_step_25282 ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have h_step_30850 : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ h_step_25282) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [aux_sym_6910, mulVec_smul] at h_step_30850
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun h_step_30850 j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ aux_sym_8733 τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ h_step_25282) j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp

theorem aux_lem_6368 : auxDef_13898 := by
  intro hq hnz hfac g M τ τ' R b hM _ hτ hτ' h_step_1732 h_step_30331
  obtain ⟨A, l, c0, hF⟩ := hfac g τ τ' R b hτ hτ' h_step_1732
  obtain ⟨P, Q, S, T, hcong, h_step_30274, hR⟩ := matrix_complex_eq_lem_3 hM τ τ' R b h_step_30331
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (A + Aᵀ) with h_step_18648
  have h_step_593 : B.IsSymm := by
    rw [IsSymm, h_step_18648, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have aux_sym_8385 := complex_of_matrix_exp_lem hq hnz two_pos (dvd_refl 2) hτ hτ' hF
  have h_step_26973 : ∀ j, aux_sym_8733 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [aux_sym_8733, aux_sym_8650, aux_sym_4664, add_zero]
  have h_step_25128 : ∀ j, aux_sym_8733 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [aux_sym_8733, aux_sym_8650, aux_sym_4664, mulVec_zero, zero_add]
  have h_step_35973 : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine eq_of_matrix_complex_lem_247 fun j => ?_
    have h := aux_sym_8385 (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [h_step_26973, mulVec_mulVec, h_step_30274, add_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_74,
        complex_eq_of_matrix_lem_74]
      rfl)
    rw [h_step_26973, mulVec_mulVec, aux_sym_8650] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_74]
  have hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine eq_of_matrix_complex_lem_247 fun j => ?_
    have h := aux_sym_8385 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [h_step_25128, hR, add_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_74, complex_eq_of_matrix_lem_74]
      rfl)
    rw [h_step_25128, aux_sym_4664, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_74]
  obtain ⟨h_step_14034, hact⟩ :=
    eq_of_matrix_complex_lem_189 τ τ' R B P Q S T hτ.1 hτ'.1 h_step_593 hBS h_step_35973 h_step_30274 hR
  exact ⟨_, h_step_14034, hcong, hact⟩

end aux_sym_5167.aux_sym_6953


