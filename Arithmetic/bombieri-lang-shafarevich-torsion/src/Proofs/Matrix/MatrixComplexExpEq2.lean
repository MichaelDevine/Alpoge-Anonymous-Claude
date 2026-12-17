module
public import Proofs.Integration.IntegralMvpolyMatrix

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma eq_of_matrix_complex_lem_139 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ)
    (k : Fin g → ℤ) : matrixComplexExpDef_30 τ (α + fun j => (k j : ℝ)) β = matrixComplexExpDef_30 τ α β := by
  unfold matrixComplexExpDef_30
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (n j : ℂ) + (((α + fun j => (k j : ℝ)) j : ℝ) : ℂ)) =
      fun j => (((Equiv.addRight k n) j : ℤ) : ℂ) + (α j : ℂ) := by
    ext j
    simp only [Pi.add_apply, Equiv.coe_addRight, Int.cast_add, ofReal_add, ofReal_intCast]
    ring
  rw [hu]

private lemma exp_of_matrix_complex_lem_8 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ)
    (k : Fin g → ℤ) : matrixComplexExpDef_30 τ α (β + fun j => (k j : ℝ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * matrixComplexExpDef_30 τ α β := by
  unfold matrixComplexExpDef_30
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h_step_16954 : ((fun j => (n j : ℂ) + α j) ⬝ᵥ
      fun j => (((β + fun j => (k j : ℝ)) j : ℝ) : ℂ)) =
      ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) +
        (((∑ j, n j * k j : ℤ)) : ℂ) + ((α ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.add_apply, ofReal_add, ofReal_intCast, Int.cast_sum, Int.cast_mul,
      ofReal_sum, ofReal_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_step_16954]
  set A := Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ) + α j)
  set B := (fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)
  set r : ℂ := ((α ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ)
  have hsplit : A + 2 * Real.pi * I * (B + ((∑ j, n j * k j : ℤ) : ℂ) + r) =
      (2 * Real.pi * I * r + (A + 2 * Real.pi * I * B)) +
        ((∑ j, n j * k j : ℤ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add]

private lemma eq_of_matrix_complex_lem_89 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) :
    matrixComplexExpDef_30 τ (-α) (-β) = matrixComplexExpDef_30 τ α β := by
  unfold matrixComplexExpDef_30
  conv_lhs => rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((Equiv.neg (Fin g → ℤ) n) j : ℤ) : ℂ) + (((-α) j : ℝ) : ℂ)) =
      -fun j => (n j : ℂ) + α j := by
    ext j
    simp only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, ofReal_neg]
    ring
  have hb : (fun j => (((-β) j : ℝ) : ℂ)) = -fun j => (β j : ℂ) := by
    ext j
    simp
  rw [hu, hb, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg,
    neg_neg]

private lemma of_matrix_complex_lem_75 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : aux_sym_10374 g M) : matrixComplexDef_138 M τ c =
      matrixComplexExpDef_30 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M) := by
  unfold matrixComplexDef_138 aux_sym_3667 matrixComplexExpDef_30
  refine tsum_congr fun n => ?_
  simp only [Pi.zero_apply, zero_add, ofReal_div, ofReal_natCast]

theorem aux_lem_29545 : matrixComplexExpDef_21 := fun _ =>
  ⟨fun τ α β k => ⟨eq_of_matrix_complex_lem_139 τ α β k, exp_of_matrix_complex_lem_8 τ α β k⟩,
    eq_of_matrix_complex_lem_89, of_matrix_complex_lem_75⟩

end aux_sym_5167.aux_sym_6953
