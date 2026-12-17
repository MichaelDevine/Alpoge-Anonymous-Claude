module
public import Proofs.Matrix.MatrixDetSubmonoid
public import Proofs.Matrix.MatrixDetComplexEq33
public import Proofs.General.AuxLemmas164
public import Proofs.MvPolynomial.MvpolyPolyMatrix49

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem complex_of_matrix_lem_71 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : AuxNs1421 (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem det_of_matrix_complex_lem_10 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    IsUnit τ.det ∧ AuxNs1421 (-τ⁻¹) := by
  obtain ⟨h1, h2, -⟩ :=
    aux_lem_33507 g (J (Fin g) ℤ) (SymplecticGroup.J_mem _ _) τ hτ
  have hd : matrixComplexDef_19 (J (Fin g) ℤ) τ = τ := by
    simp [matrixComplexDef_19, J]
  have hm : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have ha : matrixComplexDef_22 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    rw [matrixComplexDef_22, hd]
    simp [matrixComplexDef_17, J, hm]
  rw [hd] at h1
  rw [ha] at h2
  exact ⟨h1, h2⟩

private theorem eq_of_matrix_det_lem_96 {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

private theorem eq_of_matrix_complex_lem_29 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexExpDef_30 τ 0 0 = matrixComplexExpDef_12 τ 0 0 0 := by
  unfold matrixComplexExpDef_30 matrixComplexExpDef_12
  congr 1
  ext n
  have h0 : (fun j => (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = 0 := by
    funext j
    simp
  have aux_sym_6589 : (fun j => (n j : ℂ) + (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = complexDef_594 n + 0 := by
    funext j
    simp [complexDef_594]
  rw [h0, aux_sym_6589]
  simp

private theorem det_complex_eq_of_matrix_lem_5 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm)
    (aux_sym_6395 : IsUnit ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det) :
    ∃ κ : ℂ, κ ^ 2 = ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
      matrixComplexExpDef_30 (τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) 0 0 = κ * matrixComplexExpDef_30 τ 0 0 := by
  set C : Matrix (Fin g) (Fin g) ℤ := 2 • B with h_step_29206
  have hC : C.IsSymm := hB.smul 2
  obtain ⟨hshift, -, -⟩ := aux_lem_29545 g
  set aux_sym_2428 : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ) with h_step_10688
  obtain ⟨hu, h₁⟩ := det_of_matrix_complex_lem_10 hτ
  have h₂ := complex_of_matrix_lem_71 h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -aux_sym_2428 := by
    ext i j
    simp [aux_sym_2428]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + aux_sym_2428 = (aux_sym_2428 * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -aux_sym_2428 = -((aux_sym_2428 * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hP : IsUnit ((aux_sym_2428 * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact aux_sym_6395.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -aux_sym_2428)⁻¹ = τ * (aux_sym_2428 * τ + 1)⁻¹ := by
    rw [hτ₂, eq_of_matrix_det_lem_96 hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  obtain ⟨k₁, hk₁, hθ₁⟩ := aux_lem_32358 g τ hτ
  obtain ⟨k₂, hk₂, h_step_37093⟩ := aux_lem_32358 g _ h₂
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (aux_sym_2428 * τ + 1).det) * hI + (aux_sym_2428 * τ + 1).det * hd
  · have ht := aux_lem_23481 g _ h₁ (-C) hC.neg 0 0
    rw [hcast] at ht
    have hk : ((0 : Fin g → ℝ) + (-C).map (Int.cast : ℤ → ℝ) *ᵥ (0 : Fin g → ℝ) +
        fun j => (((-C) j j : ℤ) : ℝ) / 2) = 0 + fun j => (((-B j j : ℤ)) : ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, mulVec_zero, zero_add, add_zero, C,
        Matrix.neg_apply, Matrix.smul_apply, Int.cast_neg]
      rw [two_nsmul]
      push_cast
      ring
    have hs := (hshift (-τ⁻¹) 0 0 fun j => -B j j).2
    rw [← hτ₃, h_step_37093, neg_zero, ht, hk, hs, hθ₁]
    simp
    ring

private theorem matrix_complex_ne_zero_lem_6 :
    matrixComplexExpDef_12 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 ≠ 0 := by
  set f : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * ∑ j, ((n j : ℝ) + 0) ^ 2)) with hf
  have h_step_12338 : ∀ n : Fin g → ℤ,
      exp (Real.pi * I * ((complexDef_594 n + 0) ⬝ᵥ (I • (1 : Matrix (Fin g) (Fin g) ℂ)) *ᵥ
          (complexDef_594 n + 0)) + 2 * Real.pi * I * ((complexDef_594 n + 0) ⬝ᵥ (0 + 0))) =
        ((f n : ℝ) : ℂ) := by
    intro n
    rw [hf, Complex.ofReal_exp]
    congr 1
    simp only [add_zero, dotProduct_zero, mul_zero, smul_mulVec, one_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    simp only [complexDef_594, dotProduct]
    push_cast
    simp only [sq]
    linear_combination (↑Real.pi * ∑ j, (n j : ℂ) * (n j : ℂ)) * I_sq
  have hsum : Summable f := by
    have aux_sym_8200 := AuxNs1265.prod_lem_51 (g := g)
      (fun _ n => Real.exp (-(Real.pi * ((n : ℝ) + 0) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun _ => AuxNs1265.exp_lem_10 Real.pi_pos 0
    refine aux_sym_8200.congr fun n => ?_
    simp only [hf]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑' n, f n := hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have heq : matrixComplexExpDef_12 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold matrixComplexExpDef_12
    exact tsum_congr h_step_12338
  rw [heq]
  exact_mod_cast hpos.ne'

private theorem matrix_complex_lem_41 : AuxNs1421 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact Matrix.PosDef.one

private theorem mem_of_matrix_lem_5 {B : Matrix (Fin g) (Fin g) ℤ}
    (hB : B.IsSymm) : fromBlocks 1 0 (2 • B) 1 ∈ symplecticGroup (Fin g) ℤ :=
  SymplecticGroup.fromBlocks_mem_iff.2
    ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hB.eq], by simp,
      by simp⟩

private theorem of_matrix_lem_209 (B : Matrix (Fin g) (Fin g) ℤ) :
    AuxNs5772 2 (fromBlocks 1 0 (2 • B) 1) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [-nsmul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

theorem aux_lem_27293 : matrixDetComplexDef_9 := by
  intro g B hB
  set γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (2 • B) 1 with h_step_12806
  have hγ : γ ∈ symplecticGroup (Fin g) ℤ := mem_of_matrix_lem_5 hB
  have h2 : AuxNs5772 2 γ := of_matrix_lem_209 B
  set τ : Matrix (Fin g) (Fin g) ℂ := I • 1 with h_step_20118
  have hτ : AuxNs1421 τ := matrix_complex_lem_41
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, -, hs⟩ := complex_ne_zero_of_matrix_lem_7 hγ h2 hτ
  refine ⟨s, hs, ?_⟩
  have hden : matrixComplexDef_27 γ τ = (2 • B).map (Int.cast : ℤ → ℂ) * τ + 1 := by
    simp [matrixComplexDef_27, γ, fromBlocks_map]
  have hact : matrixComplexDef_3 γ τ = τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹ := by
    rw [matrixComplexDef_3, hden]
    simp [γ, fromBlocks_map]
  have aux_sym_6395 : IsUnit (matrixComplexDef_27 γ τ).det := (aux_lem_33507 g γ hγ τ hτ).1
  rw [hden] at aux_sym_6395
  obtain ⟨κ, hκ, hθ⟩ := det_complex_eq_of_matrix_lem_5 hτ hB aux_sym_6395
  have h0 := hs 0
  simp only [mulVec_zero, zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [hact, ← eq_of_matrix_complex_lem_29, hθ, eq_of_matrix_complex_lem_29] at h0
  have aux_sym_8036 : matrixComplexExpDef_12 τ 0 0 0 ≠ 0 := matrix_complex_ne_zero_lem_6
  have h_step_53708 : s = κ := (mul_right_cancel₀ aux_sym_8036 h0).symm
  rw [hden, h_step_53708, hκ]

end aux_sym_5167.aux_sym_6953

