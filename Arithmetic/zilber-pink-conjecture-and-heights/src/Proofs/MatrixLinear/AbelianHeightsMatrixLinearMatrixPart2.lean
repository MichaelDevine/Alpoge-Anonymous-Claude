module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetZmod
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart67
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart23
public import Proofs.PolynomialRings.AbelianHeightsMatrixSumMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem matrix_linear_prop_of_matrix_lem_294 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : Siegel (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem det_prop_of_matrix_lem_34 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    IsUnit τ.det ∧ Siegel (-τ⁻¹) := by
  obtain ⟨h1, h2, -⟩ :=
    matrix_linear_eq_lem_14128 g (J (Fin g) ℤ) (SymplecticGroup.J_mem _ _) τ hτ
  have hd : matrixMatrixDef_46 (J (Fin g) ℤ) τ = τ := by
    simp [matrixMatrixDef_46, J]
  have hm : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have ha : matrixMatrixDef_50 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    rw [matrixMatrixDef_50, hd]
    simp [matrixMatrixDef_42, J, hm]
  rw [hd] at h1
  rw [ha] at h2
  exact ⟨h1, h2⟩

private theorem matrix_linear_eq_of_matrix_det_lem_164 {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

private theorem matrix_linear_eq_of_matrix_lem_158 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixSumMatrixDef_32 τ 0 0 = sumMatrixDef_6 τ 0 0 0 := by
  unfold matrixSumMatrixDef_32 sumMatrixDef_6
  congr 1
  ext n
  have h0 : (fun j => (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = 0 := by
    funext j
    simp
  have core_arithmetic_eq_lem_15176 : (fun j => (n j : ℂ) + (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = matrixDef_858 n + 0 := by
    funext j
    simp [matrixDef_858]
  rw [h0, core_arithmetic_eq_lem_15176]
  simp

private theorem det_eq_of_matrix_lem_64 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm)
    (diff_det_eq_of_matrix_lem_6 : IsUnit ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det) :
    ∃ κ : ℂ, κ ^ 2 = ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
      matrixSumMatrixDef_32 (τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) 0 0 = κ * matrixSumMatrixDef_32 τ 0 0 := by
  set C : Matrix (Fin g) (Fin g) ℤ := 2 • B with h_step_hyp_33144
  have hC : C.IsSymm := hB.smul 2
  obtain ⟨hshift, -, -⟩ := core_arithmetic_eq_lem_22856 g
  set CoreArithmeticNs966 : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ) with h_compact_hyp_6
  obtain ⟨hu, h₁⟩ := det_prop_of_matrix_lem_34 hτ
  have h₂ := matrix_linear_prop_of_matrix_lem_294 h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -CoreArithmeticNs966 := by
    ext i j
    simp [CoreArithmeticNs966]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + CoreArithmeticNs966 = (CoreArithmeticNs966 * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -CoreArithmeticNs966 = -((CoreArithmeticNs966 * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hP : IsUnit ((CoreArithmeticNs966 * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact diff_det_eq_of_matrix_lem_6.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -CoreArithmeticNs966)⁻¹ = τ * (CoreArithmeticNs966 * τ + 1)⁻¹ := by
    rw [hτ₂, matrix_linear_eq_of_matrix_det_lem_164 hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  obtain ⟨k₁, hk₁, hθ₁⟩ := core_arithmetic_eq_lem_24968 g τ hτ
  obtain ⟨k₂, hk₂, h_step_hyp_42058⟩ := core_arithmetic_eq_lem_24968 g _ h₂
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (CoreArithmeticNs966 * τ + 1).det) * hI + (CoreArithmeticNs966 * τ + 1).det * hd
  · have ht := core_arithmetic_eq_lem_18104 g _ h₁ (-C) hC.neg 0 0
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
    rw [← hτ₃, h_step_hyp_42058, neg_zero, ht, hk, hs, hθ₁]
    simp
    ring

private theorem matrix_ne_zero_lem_46 :
    sumMatrixDef_6 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 ≠ 0 := by
  set f : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * ∑ j, ((n j : ℝ) + 0) ^ 2)) with hf
  have h_abs_hyp_36 : ∀ n : Fin g → ℤ,
      exp (Real.pi * I * ((matrixDef_858 n + 0) ⬝ᵥ (I • (1 : Matrix (Fin g) (Fin g) ℂ)) *ᵥ
          (matrixDef_858 n + 0)) + 2 * Real.pi * I * ((matrixDef_858 n + 0) ⬝ᵥ (0 + 0))) =
        ((f n : ℝ) : ℂ) := by
    intro n
    rw [hf, Complex.ofReal_exp]
    congr 1
    simp only [add_zero, dotProduct_zero, mul_zero, smul_mulVec, one_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    simp only [matrixDef_858, dotProduct]
    push_cast
    simp only [sq]
    linear_combination (↑Real.pi * ∑ j, (n j : ℂ) * (n j : ℂ)) * I_sq
  have hsum : Summable f := by
    have mvpoly_poly_tot_deg_le_lem_206 := CombinatoricsGraphNs166.matrix_linear_prop_of_abs_prod_lem (g := g)
      (fun _ n => Real.exp (-(Real.pi * ((n : ℝ) + 0) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun _ => CombinatoricsGraphNs166.exp_eq_lem_18 Real.pi_pos 0
    refine mvpoly_poly_tot_deg_le_lem_206.congr fun n => ?_
    simp only [hf]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑' n, f n := hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have heq : sumMatrixDef_6 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold sumMatrixDef_6
    exact tsum_congr h_abs_hyp_36
  rw [heq]
  exact_mod_cast hpos.ne'

private theorem matrix_eq_lem_2674 : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact Matrix.PosDef.one

private theorem matrix_linear_mem_of_matrix_lem_6 {B : Matrix (Fin g) (Fin g) ℤ}
    (hB : B.IsSymm) : fromBlocks 1 0 (2 • B) 1 ∈ symplecticGroup (Fin g) ℤ :=
  SymplecticGroup.fromBlocks_mem_iff.2
    ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hB.eq], by simp,
      by simp⟩

private theorem matrix_linear_prop_of_matrix_lem_158 (B : Matrix (Fin g) (Fin g) ℤ) :
    CoreArithmeticNs3394 2 (fromBlocks 1 0 (2 • B) 1) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [-nsmul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

theorem matrix_eq_lem_2482 : IsMatrixDetExistsPred10 := by
  intro g B hB
  set γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (2 • B) 1 with h_step_hyp_14522
  have hγ : γ ∈ symplecticGroup (Fin g) ℤ := matrix_linear_mem_of_matrix_lem_6 hB
  have h2 : CoreArithmeticNs3394 2 γ := matrix_linear_prop_of_matrix_lem_158 B
  set τ : Matrix (Fin g) (Fin g) ℂ := I • 1 with h_step_hyp_22742
  have hτ : Siegel τ := matrix_eq_lem_2674
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, -, hs⟩ := core_arithmetic_ne_zero_of_matrix_lem_8 hγ h2 hτ
  refine ⟨s, hs, ?_⟩
  have hden : matrixMatrixDef_60 γ τ = (2 • B).map (Int.cast : ℤ → ℂ) * τ + 1 := by
    simp [matrixMatrixDef_60, γ, fromBlocks_map]
  have hact : matrixMatrixDef_20 γ τ = τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹ := by
    rw [matrixMatrixDef_20, hden]
    simp [γ, fromBlocks_map]
  have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixMatrixDef_60 γ τ).det := (matrix_linear_eq_lem_14128 g γ hγ τ hτ).1
  rw [hden] at diff_det_eq_of_matrix_lem_6
  obtain ⟨κ, hκ, hθ⟩ := det_eq_of_matrix_lem_64 hτ hB diff_det_eq_of_matrix_lem_6
  have h0 := hs 0
  simp only [mulVec_zero, zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [hact, ← matrix_linear_eq_of_matrix_lem_158, hθ, matrix_linear_eq_of_matrix_lem_158] at h0
  have coeff_ne_zero_of_val_lem : sumMatrixDef_6 τ 0 0 0 ≠ 0 := matrix_ne_zero_lem_46
  have h_step_hyp_60680 : s = κ := (mul_right_cancel₀ coeff_ne_zero_of_val_lem h0).symm
  rw [hden, h_step_hyp_60680, hκ]

end Arithmetic2.AbelianHeights

