module
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma core_arithmetic_eq_of_matrix_lem_364 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) :
    matrixMatrixDef_236 τ (fun j => (N : ℤ) * p j) (fun j => (N : ℤ) * q j) =
      (N : ℂ) • matrixMatrixDef_236 τ p q := by
  ext j
  simp only [matrixMatrixDef_236, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma core_arithmetic_ne_zero_of_matrix_lem_2 (hQ : IsMatrixEqPred70) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    ∃ e : ℂ, e ≠ 0 ∧
      matrixMatrixDef_128 N τ (z + (N : ℂ) • matrixMatrixDef_236 τ p q) = e • matrixMatrixDef_128 N τ z := by
  set P : Fin g → ℂ := fun j => (((N : ℤ) * p j : ℤ) : ℂ) with hP
  refine ⟨exp (-(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ z)), exp_ne_zero _, ?_⟩
  funext c
  have h_le_hyp_4490 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul]
  rw [← core_arithmetic_eq_of_matrix_lem_364, hQ g N τ z _ _ c hτ]
  congr 1
  have h1 : P ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      P ⬝ᵥ z + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [hP, dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ (fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [h1, h2]
  rw [show -(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I *
        (P ⬝ᵥ z + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ)) +
        2 * Real.pi * I * ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) =
      (-(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ z)) +
        (((∑ j, ((c.1 j : ℕ) : ℤ) * q j) - ∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) *
          (2 * Real.pi * I) by push_cast; ring]
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma core_arithmetic_eq_of_cont_lem_4 {f : (Fin g → ℂ) → ℝ} (hf : Continuous f) (n : (Fin g → ℂ) → ℤ)
    (hn : ∀ z, f z = n z) (a b : Fin g → ℂ) : n a = n b := by
  have key : ∀ a b, n a ≤ n b → n a = n b := by
    intro a b hab
    by_contra coeff_ne_zero_of_val_lem
    have hlt : n a < n b := lt_of_le_of_ne hab coeff_ne_zero_of_val_lem
    have hlt' : (n a : ℝ) + 1 ≤ n b := by exact_mod_cast hlt
    obtain ⟨w, hw⟩ := intermediate_value_univ a b hf
      (show (n a : ℝ) + 1 / 2 ∈ Set.Icc (f a) (f b) by
        rw [hn, hn]; constructor <;> linarith)
    rw [hn] at hw
    have h1 : n a < n w := by exact_mod_cast (show (n a : ℝ) < n w by linarith)
    have h2 : n w < n a + 1 := by exact_mod_cast (show (n w : ℝ) < n a + 1 by linarith)
    omega
  rcases le_total (n a) (n b) with h | h
  · exact key a b h
  · exact (key b a h).symm

private lemma sum_eq_of_matrix_lem_284 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ)
    (j : Fin g) : (((N : ℂ) • matrixMatrixDef_236 τ p q) j).im = N * ∑ k, (τ j k).im * p k := by
  simp [matrixMatrixDef_236, mulVec, dotProduct, Complex.im_sum]

private lemma sum_eq_of_matrix_lem_16 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ)
    (j : Fin g) :
    (((N : ℂ) • matrixMatrixDef_236 τ p q) j).re = N * (∑ k, (τ j k).re * p k + q j) := by
  simp [matrixMatrixDef_236, mulVec, dotProduct, Complex.re_sum]

private lemma core_arithmetic_eq_of_matrix_det_lem_42 (N : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsUnit (τ.map Complex.im).det) (p q : Fin g → ℤ) :
    ((τ.map Complex.im)⁻¹ *ᵥ fun k => (((N : ℂ) • matrixMatrixDef_236 τ p q) k).im) =
      fun j => (N : ℝ) * p j := by
  have h : (fun k => (((N : ℂ) • matrixMatrixDef_236 τ p q) k).im) =
      τ.map Complex.im *ᵥ fun j => (N : ℝ) * p j := by
    funext k
    rw [sum_eq_of_matrix_lem_284]
    simp only [mulVec, dotProduct, map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h, mulVec_mulVec, nonsing_inv_mul _ hτ, one_mulVec]

theorem core_arithmetic_ne_zero_lem_510 : IsMatrixLinearEqPred1248 := by
  intro hQ hInj g N τ τ' F hN hτ hτ' hF h_step_hyp_2004 p q
  have val_fld_4070 : N ≠ 0 := by omega
  have log_le_fld_16 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr val_fld_4070
  set shift : Fin g → ℂ := (N : ℂ) • matrixMatrixDef_236 τ p q with hshift
  set d : (Fin g → ℂ) → Fin g → ℂ := fun z => F (z + shift) - F z with hd
  have hdc : Continuous d := (hF.comp (continuous_id.add continuous_const)).sub hF
  have h_step_hyp_7594 : ∀ z, ∃ polynomialRingsDef_1072 : (Fin g → ℤ) × (Fin g → ℤ),
      d z = (N : ℂ) • matrixMatrixDef_236 τ' polynomialRingsDef_1072.1 polynomialRingsDef_1072.2 := by
    intro z
    obtain ⟨κ₁, hκ₁, h₁⟩ := h_step_hyp_2004 z
    obtain ⟨κ₂, hκ₂, h₂⟩ := h_step_hyp_2004 (z + shift)
    obtain ⟨e, he, h₃⟩ := core_arithmetic_ne_zero_of_matrix_lem_2 hQ val_fld_4070 hτ.1 z p q
    have hP : IsMatrixExistsPred224 N τ' τ' (F z) (F (z + shift)) := by
      refine ⟨κ₂ * e / κ₁, div_ne_zero (mul_ne_zero hκ₂ he) hκ₁, ?_⟩
      rw [h₂, h₁, h₃, smul_smul, smul_smul]
      congr 1
      field_simp
    obtain ⟨p', q', h⟩ := hInj g N τ' (F z) (F (z + shift)) hN hτ' hP
    exact ⟨(p', q'), by simp only [hd, h]; abel⟩
  choose polynomialRingsDef_1072 hpq using h_step_hyp_7594
  have hunit : IsUnit (τ'.map Complex.im).det :=
    isUnit_iff_ne_zero.mpr (hτ'.2.det_pos).ne'
  have hp : ∀ z, (polynomialRingsDef_1072 z).1 = (polynomialRingsDef_1072 0).1 := by
    intro z
    funext j
    refine core_arithmetic_eq_of_cont_lem_4 (f := fun w => ((τ'.map Complex.im)⁻¹ *ᵥ fun k => (d w k).im) j / N)
      ?_ (fun w => (polynomialRingsDef_1072 w).1 j) ?_ z 0
    · simp only [mulVec, dotProduct]
      exact (continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_im.comp ((continuous_apply k).comp hdc))).div_const _
    · intro w
      rw [hpq w, core_arithmetic_eq_of_matrix_det_lem_42 N hunit]
      field_simp
  have hq : ∀ z, (polynomialRingsDef_1072 z).2 = (polynomialRingsDef_1072 0).2 := by
    intro z
    funext j
    refine core_arithmetic_eq_of_cont_lem_4
      (f := fun w => (d w j).re / N - ∑ k, (τ' j k).re * ((polynomialRingsDef_1072 0).1 k : ℝ))
      ?_ (fun w => (polynomialRingsDef_1072 w).2 j) ?_ z 0
    · exact ((Complex.continuous_re.comp ((continuous_apply j).comp hdc)).div_const _).sub
        continuous_const
    · intro w
      rw [hpq w, sum_eq_of_matrix_lem_16, hp w]
      field_simp
      ring
  refine ⟨d 0, fun z => ?_⟩
  have hz : d z = d 0 := by
    rw [hpq z, hpq 0, hp z, hq z]
  rw [← hz]
  simp only [hd]
  abel

end Arithmetic2.AbelianHeights
