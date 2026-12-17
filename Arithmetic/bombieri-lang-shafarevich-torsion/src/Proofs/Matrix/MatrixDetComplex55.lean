module
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep3

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma complex_of_matrix_lem_26 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) :
    aux_sym_8733 τ (fun j => (N : ℤ) * p j) (fun j => (N : ℤ) * q j) =
      (N : ℂ) • aux_sym_8733 τ p q := by
  ext j
  simp only [aux_sym_8733, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma aux_lem_3981 (hQ : matrixComplexExpDef_31) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    ∃ e : ℂ, e ≠ 0 ∧
      matrixComplexDef_77 N τ (z + (N : ℂ) • aux_sym_8733 τ p q) = e • matrixComplexDef_77 N τ z := by
  set P : Fin g → ℂ := fun j => (((N : ℤ) * p j : ℤ) : ℂ) with hP
  refine ⟨exp (-(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ z)), exp_ne_zero _, ?_⟩
  funext c
  have h_step_16341 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul]
  rw [← complex_of_matrix_lem_26, hQ g N τ z _ _ c hτ]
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

private lemma eq_of_complex_continuous_lem_12 {f : (Fin g → ℂ) → ℝ} (hf : Continuous f) (n : (Fin g → ℂ) → ℤ)
    (hn : ∀ z, f z = n z) (a b : Fin g → ℂ) : n a = n b := by
  have key : ∀ a b, n a ≤ n b → n a = n b := by
    intro a b hab
    by_contra aux_sym_8036
    have hlt : n a < n b := lt_of_le_of_ne hab aux_sym_8036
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

private lemma complex_sum_eq_of_matrix_lem_6 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ)
    (j : Fin g) : (((N : ℂ) • aux_sym_8733 τ p q) j).im = N * ∑ k, (τ j k).im * p k := by
  simp [aux_sym_8733, mulVec, dotProduct, Complex.im_sum]

private lemma complex_sum_eq_of_matrix_lem (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ)
    (j : Fin g) :
    (((N : ℂ) • aux_sym_8733 τ p q) j).re = N * (∑ k, (τ j k).re * p k + q j) := by
  simp [aux_sym_8733, mulVec, dotProduct, Complex.re_sum]

private lemma complex_of_matrix_det_lem_6 (N : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsUnit (τ.map Complex.im).det) (p q : Fin g → ℤ) :
    ((τ.map Complex.im)⁻¹ *ᵥ fun k => (((N : ℂ) • aux_sym_8733 τ p q) k).im) =
      fun j => (N : ℝ) * p j := by
  have h : (fun k => (((N : ℂ) • aux_sym_8733 τ p q) k).im) =
      τ.map Complex.im *ᵥ fun j => (N : ℝ) * p j := by
    funext k
    rw [complex_sum_eq_of_matrix_lem_6]
    simp only [mulVec, dotProduct, map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h, mulVec_mulVec, nonsing_inv_mul _ hτ, one_mulVec]

theorem aux_lem_20684 : auxDef_9010 := by
  intro hQ hInj g N τ τ' F hN hτ hτ' hF h_step_1732 p q
  have aux_sym_6804 : N ≠ 0 := by omega
  have aux_sym_3331 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr aux_sym_6804
  set shift : Fin g → ℂ := (N : ℂ) • aux_sym_8733 τ p q with hshift
  set d : (Fin g → ℂ) → Fin g → ℂ := fun z => F (z + shift) - F z with hd
  have hdc : Continuous d := (hF.comp (continuous_id.add continuous_const)).sub hF
  have h_step_6662 : ∀ z, ∃ aux_sym_9366 : (Fin g → ℤ) × (Fin g → ℤ),
      d z = (N : ℂ) • aux_sym_8733 τ' aux_sym_9366.1 aux_sym_9366.2 := by
    intro z
    obtain ⟨κ₁, hκ₁, h₁⟩ := h_step_1732 z
    obtain ⟨κ₂, hκ₂, h₂⟩ := h_step_1732 (z + shift)
    obtain ⟨e, he, h₃⟩ := aux_lem_3981 hQ aux_sym_6804 hτ.1 z p q
    have hP : matrixComplexDef_174 N τ' τ' (F z) (F (z + shift)) := by
      refine ⟨κ₂ * e / κ₁, div_ne_zero (mul_ne_zero hκ₂ he) hκ₁, ?_⟩
      rw [h₂, h₁, h₃, smul_smul, smul_smul]
      congr 1
      field_simp
    obtain ⟨p', q', h⟩ := hInj g N τ' (F z) (F (z + shift)) hN hτ' hP
    exact ⟨(p', q'), by simp only [hd, h]; abel⟩
  choose aux_sym_9366 hpq using h_step_6662
  have hunit : IsUnit (τ'.map Complex.im).det :=
    isUnit_iff_ne_zero.mpr (hτ'.2.det_pos).ne'
  have hp : ∀ z, (aux_sym_9366 z).1 = (aux_sym_9366 0).1 := by
    intro z
    funext j
    refine eq_of_complex_continuous_lem_12 (f := fun w => ((τ'.map Complex.im)⁻¹ *ᵥ fun k => (d w k).im) j / N)
      ?_ (fun w => (aux_sym_9366 w).1 j) ?_ z 0
    · simp only [mulVec, dotProduct]
      exact (continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_im.comp ((continuous_apply k).comp hdc))).div_const _
    · intro w
      rw [hpq w, complex_of_matrix_det_lem_6 N hunit]
      field_simp
  have hq : ∀ z, (aux_sym_9366 z).2 = (aux_sym_9366 0).2 := by
    intro z
    funext j
    refine eq_of_complex_continuous_lem_12
      (f := fun w => (d w j).re / N - ∑ k, (τ' j k).re * ((aux_sym_9366 0).1 k : ℝ))
      ?_ (fun w => (aux_sym_9366 w).2 j) ?_ z 0
    · exact ((Complex.continuous_re.comp ((continuous_apply j).comp hdc)).div_const _).sub
        continuous_const
    · intro w
      rw [hpq w, complex_sum_eq_of_matrix_lem, hp w]
      field_simp
      ring
  refine ⟨d 0, fun z => ?_⟩
  have hz : d z = d 0 := by
    rw [hpq z, hpq 0, hp z, hq z]
  rw [← hz]
  simp only [hd]
  abel

end aux_sym_5167.aux_sym_6953
