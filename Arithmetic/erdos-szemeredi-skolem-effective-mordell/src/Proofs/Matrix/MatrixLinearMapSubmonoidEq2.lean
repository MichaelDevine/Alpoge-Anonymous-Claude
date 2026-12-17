module
public import Proofs.Matrix.MatrixDetComplex36
import Proofs.MvPolynomial.MvpolyMatrixComplex52
import Proofs.Matrix.MatrixComplexDeriv15
import Proofs.Measure.MeasurableMeasureMatrix
import Proofs.Matrix.MatrixComplexDerivLe
import Proofs.Matrix.MatrixComplexExp
import Proofs.Matrix.MatrixDetRingHomLe2
import Proofs.Matrix.MatrixPrimeFinsetEq
import Proofs.Matrix.MatrixDetComplexEq3
import Proofs.Matrix.MatrixComplex11
import Proofs.Matrix.MatrixDetRingHom16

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
      τ' = matrixComplexDef_3 (fromBlocks T (-Q) (-S) P) τ ∧
      Rᵀ * (P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ) = 1 := by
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
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_, h2⟩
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

private lemma aux_sym_8650 (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma aux_sym_4664 : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma eq_of_complex_lem_104 (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    aux_sym_8733 τ (p + r) (q + s) = aux_sym_8733 τ p q + aux_sym_8733 τ r s := by
  simp only [aux_sym_8733, complex_eq_lem_178, mulVec_add]
  abel

private lemma complex_eq_of_matrix_lem_5 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    aux_sym_8733 τ (k • p) (k • q) = (k : ℂ) • aux_sym_8733 τ p q := by
  simp only [aux_sym_8733, complex_eq_lem_27, mulVec_smul, smul_add]

private def matrixDef_233 (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma complex_eq_lem_517 (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (matrixDef_233 v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [matrixDef_233]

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
    (h_step_7190 : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : AuxNs1421 τ) (hτ' : AuxNs1421 τ')
    (hF : ∀ z, matrixComplexDef_77 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • matrixComplexDef_77 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ aux_sym_8733 τ p q = aux_sym_8733 τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ aux_sym_8733 τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have aux_sym_6804 : N ≠ 0 := by omega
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
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z h_step_7190 hN2 hτ)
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

private lemma exp_eq_of_complex_lem_6 (U V W : ℂ) : exp (U - V + W) = exp U * exp (W - V) := by
  rw [← exp_add]
  ring_nf

private lemma exists_of_matrix_complex_lem_3 (hInj : matrixComplexDef_144) {M : ℕ} (aux_sym_7333 : 0 < M)
    (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (hτ' : AuxNs1421 τ')
    (h_step_1732 : ∀ z, matrixComplexDef_174 M τ τ' z (R *ᵥ z)) (p q : Fin g → ℤ) :
    ∃ p'' q'' : Fin g → ℤ, R *ᵥ aux_sym_8733 τ p q =
      aux_sym_8733 τ' (p + (M : ℤ) • p'') (q + (M : ℤ) • q'') := by
  obtain ⟨κ, hκ, h_step_19575⟩ := h_step_1732 (aux_sym_8733 τ p q)
  obtain ⟨aux_sym_6518, h_step_30784, h_step_44143⟩ := h_step_1732 0
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  have key : matrixComplexDef_174 M τ' τ' (aux_sym_8733 τ' p q) (R *ᵥ aux_sym_8733 τ p q) := by
    refine ⟨κ * exp (-(Real.pi * I * (pc ⬝ᵥ τ *ᵥ pc))) /
      (aux_sym_6518 * exp (-(Real.pi * I * (pc ⬝ᵥ τ' *ᵥ pc)))),
      div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (mul_ne_zero h_step_30784 (exp_ne_zero _)), ?_⟩
    funext c
    have e1 := congrFun h_step_19575 c
    have e0 := congrFun h_step_44143 c
    have aux_sym_1323 := aux_lem_31008 g M τ 0 p q c hτ.1
    have aux_sym_1492 := aux_lem_31008 g M τ' 0 p q c hτ'.1
    simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul, mulVec_zero, zero_add]
      at e1 e0 aux_sym_1323 aux_sym_1492 ⊢
    rw [exp_eq_of_complex_lem_6] at aux_sym_1323 aux_sym_1492
    rw [e1, aux_sym_1323, aux_sym_1492, e0, hpc]
    field_simp
  obtain ⟨p'', q'', he⟩ := hInj g M τ' _ _ aux_sym_7333 hM2 hτ' key
  refine ⟨p'', q'', ?_⟩
  rw [he, eq_of_complex_lem_104, complex_eq_of_matrix_lem_5]
  push_cast
  rfl

private lemma matrix_complex_eq_lem_11 (hInj : matrixComplexDef_144) {M : ℕ}
    (aux_sym_7333 : 0 < M) (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (hτ' : AuxNs1421 τ')
    (h_step_1732 : ∀ z, matrixComplexDef_174 M τ τ' z (R *ᵥ z)) :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, AuxNs5772 M (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose aux_sym_6313 aux_sym_8277 hf using exists_of_matrix_complex_lem_3 hInj aux_sym_7333 hM2 hτ hτ' h_step_1732
  refine ⟨matrixDef_233 fun j => Pi.single j 1 + (M : ℤ) • aux_sym_6313 (Pi.single j 1) 0,
    matrixDef_233 fun j => 0 + (M : ℤ) • aux_sym_8277 (Pi.single j 1) 0,
    matrixDef_233 fun j => 0 + (M : ℤ) • aux_sym_6313 0 (Pi.single j 1),
    matrixDef_233 fun j => Pi.single j 1 + (M : ℤ) • aux_sym_8277 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, matrixDef_233, Pi.single_apply, one_apply, fromBlocks, Matrix.sub_apply]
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

private lemma eq_of_matrix_complex_lem_130 {M : ℕ} (hM : 3 ≤ M)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hc : AuxNs5772 M γ) (hc' : AuxNs5772 M γ')
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (he : matrixComplexDef_3 γ' τ = matrixComplexDef_3 γ τ) :
    γ' = γ := by
  let G : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  set aux_sym_5294 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) with h_step_28050
  have h_step_23615 : aux_sym_5294 ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hl : aux_sym_5294 * γ = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  have hr : γ * aux_sym_5294 = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  set δ := aux_sym_5294 * γ' with hδ
  have h_step_353 : δ ∈ symplecticGroup (Fin g) ℤ := Submonoid.mul_mem _ h_step_23615 hγ'
  have hfix : matrixComplexDef_3 δ τ = τ := by
    have h_step_41130 : AuxNs1421 (matrixComplexDef_3 δ τ) := (aux_lem_29930 g δ τ h_step_353 hτ).2
    have h1 : matrixComplexDef_3 γ (matrixComplexDef_3 δ τ) = matrixComplexDef_3 γ τ := by
      rw [← (aux_lem_18577 g γ δ τ hγ h_step_353 hτ).1, hδ, ← Matrix.mul_assoc, hr,
        Matrix.one_mul, he]
    have h2 := congrArg (matrixComplexDef_3 aux_sym_5294) h1
    rw [← (aux_lem_18577 g aux_sym_5294 γ _ h_step_23615 hγ h_step_41130).1,
      ← (aux_lem_18577 g aux_sym_5294 γ τ h_step_23615 hγ hτ).1, hl, aux_lem_9224,
      aux_lem_9224] at h2
    exact h2
  obtain ⟨k, hk, aux_sym_5406⟩ := aux_lem_2255 g δ τ h_step_353 hτ hfix
  have h_step_53108 : AuxNs5772 M δ := by
    intro i j
    have hsub : δ - 1 = aux_sym_5294 * ((γ' - 1) - (γ - 1)) := by
      rw [hδ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hl, Matrix.mul_one]
      abel
    rw [hsub, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (by
      rw [Matrix.sub_apply]; exact dvd_sub (hc' l j) (hc l j)) _
  have h1 := aux_lem_7394 (Fin g ⊕ Fin g) δ M k hM hk aux_sym_5406 h_step_53108
  calc γ' = γ * δ := by rw [hδ, ← Matrix.mul_assoc, hr, Matrix.one_mul]
    _ = γ := by rw [h1, Matrix.mul_one]

private def complexDef_324 (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def matrixComplexDef_140 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (complexDef_324 N p ⬝ᵥ τ *ᵥ complexDef_324 N p)) -
    2 * Real.pi * I * (complexDef_324 N p ⬝ᵥ z)

private lemma complex_exp_of_matrix_lem_7 (hQ : matrixComplexExpDef_31) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    matrixComplexDef_77 N τ (z + (N : ℂ) • aux_sym_8733 τ p q) =
      exp (matrixComplexDef_140 N τ p z) • matrixComplexDef_77 N τ z := by
  funext c
  simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul]
  rw [complex_exp_of_matrix_lem_34 hQ hN τ hτ z p q c]
  have aux_sym_6589 : complexDef_324 N p = (N : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp [complexDef_324]
  simp only [matrixComplexDef_140, aux_sym_6589, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring_nf

private lemma complex_deriv_of_matrix_lem_36 (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma matrix_complex_eq_lem_6 (hV : matrixComplexDef_55) (hI : matrixComplexDef_144)
    {N : ℕ} (h_step_7190 : 0 < N) (hN2 : 2 ∣ N) {τ τ' R : Matrix (Fin g) (Fin g) ℂ} {b : Fin g → ℂ}
    (hτ : AuxNs1421 τ) (hτ' : AuxNs1421 τ') (h_step_1732 : ∀ z, matrixComplexDef_174 N τ τ' z (R *ᵥ z + b)) :
    ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
      matrixComplexDef_77 N τ' (R *ᵥ z + b) = exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) •
        matrixComplexDef_77 N τ z := by
  have hD := aux_lem_8825
  have hQ := aux_lem_31008
  have hE := aux_lem_20665
  have aux_sym_6804 : N ≠ 0 := by omega
  choose κ h_step_18868 hκ using h_step_1732
  have hθ : ∀ z, matrixComplexDef_77 N τ z ≠ 0 := fun z => hV g N τ z h_step_7190 hN2 hτ
  have hcomp : ∀ z c, aux_sym_3667 N τ z c ≠ 0 →
      κ z = aux_sym_3667 N τ' (R *ᵥ z + b) c / aux_sym_3667 N τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, aux_sym_3667 N τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have aux_sym_398 : ∀ᶠ z in nhds z0, aux_sym_3667 N τ z c ≠ 0 :=
      (hD g N τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => aux_sym_3667 N τ' (R *ᵥ z + b) c) z0 :=
      ((hD g N τ' c hτ').comp (complex_deriv_of_matrix_lem_36 R b)) z0
    have hden : DifferentiableAt ℂ (fun z => aux_sym_3667 N τ z c) z0 := hD g N τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [aux_sym_398] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (N : ℂ) • aux_sym_8733 τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        matrixComplexDef_77 N τ' (R *ᵥ z + b + R *ᵥ ((N : ℂ) • aux_sym_8733 τ p q)) =
        (κ (z + (N : ℂ) • aux_sym_8733 τ p q) * exp (matrixComplexDef_140 N τ p z) / κ z) •
          matrixComplexDef_77 N τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ ((N : ℂ) • aux_sym_8733 τ p q) =
          R *ᵥ (z + (N : ℂ) • aux_sym_8733 τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, complex_exp_of_matrix_lem_7 hQ aux_sym_6804 hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [h_step_18868 z]
    obtain ⟨p', q', hpq⟩ := hI g N τ' (R *ᵥ 0 + b)
      (R *ᵥ 0 + b + R *ᵥ ((N : ℂ) • aux_sym_8733 τ p q)) h_step_7190 hN2 hτ'
      ⟨_, div_ne_zero (mul_ne_zero (h_step_18868 _) (exp_ne_zero _)) (h_step_18868 0), hshift 0⟩
    have h_step_24145 : R *ᵥ ((N : ℂ) • aux_sym_8733 τ p q) = (N : ℂ) • aux_sym_8733 τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (complexDef_324 N p' ᵥ* R) +
        (2 * Real.pi * I) • complexDef_324 N p,
      -(Real.pi * I * (complexDef_324 N p' ⬝ᵥ τ' *ᵥ complexDef_324 N p')) -
        2 * Real.pi * I * (complexDef_324 N p' ⬝ᵥ b) +
        Real.pi * I * (complexDef_324 N p ⬝ᵥ τ *ᵥ complexDef_324 N p), fun z => ?_⟩
    have hz := hshift z
    rw [h_step_24145, complex_exp_of_matrix_lem_7 hQ aux_sym_6804 hτ'.1] at hz
    have aux_sym_9897 := smul_left_injective ℂ (hV g N τ' (R *ᵥ z + b) h_step_7190 hN2 hτ') hz
    have h_step_2030 : κ (z + (N : ℂ) • aux_sym_8733 τ p q) =
        exp (matrixComplexDef_140 N τ' p' (R *ᵥ z + b) - matrixComplexDef_140 N τ p z) * κ z := by
      rw [exp_sub, aux_sym_9897]
      field_simp [h_step_18868 z, exp_ne_zero]
    rw [h_step_2030]
    congr 2
    simp only [matrixComplexDef_140, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, h_step_7740⟩ := hE g N τ κ (by omega) hτ hdiff h_step_18868 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, h_step_7740 z]⟩

private lemma eq_of_matrix_complex_lem_286 (hInj : matrixComplexDef_144)
    (hnz : matrixComplexDef_55) {M : ℕ} (hM : 3 ≤ M) (hM2 : 2 ∣ M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hcong : AuxNs5772 M γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {A : Matrix (Fin g) (Fin g) ℂ} {h : (Fin g → ℂ) → ℂ}
    (hθ : ∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c = h z * aux_sym_3667 M τ z c) :
    A = (matrixComplexDef_27 γ τ)⁻¹ᵀ := by
  have aux_sym_7333 : 0 < M := by omega
  have hτ' : AuxNs1421 (matrixComplexDef_3 γ τ) := (aux_lem_29930 g γ τ hγ hτ).2
  have h_step_1732 : ∀ z, matrixComplexDef_174 M τ (matrixComplexDef_3 γ τ) z (A *ᵥ z) := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g M (matrixComplexDef_3 γ τ) (A *ᵥ z) aux_sym_7333 hM2 hτ')
    have hz : h z ≠ 0 := by
      intro h0
      apply hc
      simp only [matrixComplexDef_77, Pi.zero_apply]
      rw [hθ z c, h0, zero_mul]
    refine ⟨h z, hz, funext fun c => ?_⟩
    simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul]
    exact hθ z c
  obtain ⟨aux_sym_1863, l, c0, hF⟩ := matrix_complex_eq_lem_6 hnz hInj aux_sym_7333 hM2 (b := 0) hτ hτ'
    (by simpa only [add_zero] using h_step_1732)
  obtain ⟨P, Q, S, T, h_step_11592, h_step_30274, hR⟩ := matrix_complex_eq_lem_11 hInj aux_sym_7333 hM2 hτ hτ' h_step_1732
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (aux_sym_1863 + aux_sym_1863ᵀ) with h_step_18648
  have h_step_593 : B.IsSymm := by
    rw [IsSymm, h_step_18648, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have aux_sym_8385 := complex_of_matrix_exp_lem aux_lem_31008 hnz aux_sym_7333 hM2 hτ hτ' hF
  have h_step_26973 : ∀ j, aux_sym_8733 τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [aux_sym_8733, aux_sym_8650, aux_sym_4664, add_zero]
  have h_step_25128 : ∀ j, aux_sym_8733 τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [aux_sym_8733, aux_sym_8650, aux_sym_4664, mulVec_zero, zero_add]
  have h_step_35973 : B * τ = 1 - Aᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine eq_of_matrix_complex_lem_247 fun j => ?_
    have h := aux_sym_8385 (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [h_step_26973, mulVec_mulVec, h_step_30274, add_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_74,
        complex_eq_of_matrix_lem_74]
      rfl)
    rw [h_step_26973, mulVec_mulVec, aux_sym_8650] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_74]
  have hBS : B = -(Aᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine eq_of_matrix_complex_lem_247 fun j => ?_
    have h := aux_sym_8385 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [h_step_25128, hR, add_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_74, complex_eq_of_matrix_lem_74]
      rfl)
    rw [h_step_25128, aux_sym_4664, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, complex_eq_of_matrix_lem_74]
  obtain ⟨h_step_14034, hact, hinv⟩ :=
    eq_of_matrix_complex_lem_189 τ (matrixComplexDef_3 γ τ) A B P Q S T hτ.1 hτ'.1 h_step_593 hBS h_step_35973 h_step_30274 hR
  have heq := eq_of_matrix_complex_lem_130 hM hγ h_step_14034 hcong h_step_11592 hτ hact.symm
  have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
    intro X; ext; simp
  have hden : matrixComplexDef_27 (fromBlocks T (-Q) (-S) P) τ =
      P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ := by
    simp only [matrixComplexDef_27, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [hn, neg_mul, neg_add_eq_sub]
  have h_step_31185 : Aᵀ = (matrixComplexDef_27 γ τ)⁻¹ := by
    rw [← heq, hden]
    exact (inv_eq_left_inv hinv).symm
  rw [← h_step_31185, transpose_transpose]

theorem aux_lem_5421 : auxDef_2395 := by
  intro hInj hnz g M hM hK γ hγ hcong τ hτ A h hθ
  refine ⟨?_, ?_⟩
  · exact isUnit_iff_ne_zero.2 (aux_lem_29930 g γ τ hγ hτ).1
  · have aux_sym_10106 : 6 ≤ M := Nat.le_of_dvd hM hK
    exact eq_of_matrix_complex_lem_286 hInj hnz (by omega)
      (dvd_trans (by norm_num : (2 : ℕ) ∣ 6) hK) hγ hcong hτ hθ

end aux_sym_5167.aux_sym_6953
