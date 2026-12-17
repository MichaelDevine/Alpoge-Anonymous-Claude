module
public import Proofs.Matrix.MatrixComplex12
public import Proofs.Complex.ComplexSum
public import Proofs.Matrix.MatrixDetComplex40
public import Proofs.Matrix.MatrixComplexContinuous2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem sum_eq_of_complex_lem_79 {f : (Fin (g + 1) → ℤ) → ℂ} (hf : Summable f) :
    ∑' n, f n = ∑' n' : Fin g → ℤ, ∑' m : ℤ, f (Fin.cons m n') := by
  let e : (Fin g → ℤ) × ℤ ≃ (Fin (g + 1) → ℤ) := (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)
  rw [← e.tsum_eq]
  exact (e.summable_iff.mpr hf).tsum_prod

private theorem sum_eq_of_matrix_complex_lem_33 (M : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ M *ᵥ x = x 0 * M 0 0 * x 0 + x 0 * ∑ k : Fin g, M 0 k.succ * x k.succ +
      ∑ k : Fin g, x k.succ * M k.succ 0 * x 0 + ∑ k : Fin g, x k.succ * ∑ l : Fin g, M k.succ l.succ * x l.succ := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib, mul_assoc]
  ring

private theorem sum_eq_of_complex_lem_18 (x z : Fin (g + 1) → ℂ) :
    x ⬝ᵥ z = x 0 * z 0 + ∑ k : Fin g, x k.succ * z k.succ := by
  simp only [dotProduct, Fin.sum_univ_succ]

private theorem sum_eq_of_matrix_complex_lem_5 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm)
    (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ τ *ᵥ x = τ 0 0 * x 0 ^ 2 + 2 * x 0 * ∑ k : Fin g, τ 0 k.succ * x k.succ +
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ := by
  have h : ∑ k : Fin g, x k.succ * τ k.succ 0 * x 0 = x 0 * ∑ k : Fin g, τ 0 k.succ * x k.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hτ.apply 0 k.succ]; ring
  rw [sum_eq_of_matrix_complex_lem_33, h]
  ring

private theorem sum_eq_of_matrix_complex_lem_9 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm)
    (x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ matrixComplexDef_99 τ *ᵥ x = -x 0 ^ 2 / τ 0 0 + 2 * x 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 +
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ -
        (∑ k : Fin g, τ 0 k.succ * x k.succ) ^ 2 / τ 0 0 := by
  rw [sum_eq_of_matrix_complex_lem_33]
  simp only [matrixComplexDef_99, of_apply, ↓reduceIte, Fin.succ_ne_zero]
  have h1 : ∑ k : Fin g, τ 0 k.succ / τ 0 0 * x k.succ = (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin g, x k.succ * (τ k.succ 0 / τ 0 0) * x 0 =
      x 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [hτ.apply 0 k.succ]; ring
  have h3 : ∑ k : Fin g, x k.succ * ∑ l : Fin g, (τ k.succ l.succ - τ k.succ 0 * τ 0 l.succ / τ 0 0) * x l.succ =
      ∑ k : Fin g, x k.succ * ∑ l : Fin g, τ k.succ l.succ * x l.succ -
        (∑ k : Fin g, τ 0 k.succ * x k.succ) ^ 2 / τ 0 0 := by
    rw [sq, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hτ.apply 0 k.succ]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, h3]
  ring

private theorem sum_of_matrix_complex_lem_8 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (a β : Fin (g + 1) → ℝ)
    (ζ x : Fin (g + 1) → ℂ) :
    x ⬝ᵥ (fun j => matrixComplexDef_208 τ ζ j + Function.update β 0 (a 0) j) =
      x 0 * (ζ 0 / τ 0 0 + a 0) + ∑ k : Fin g, x k.succ * (ζ k.succ + β k.succ) -
        ζ 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
  rw [sum_eq_of_complex_lem_18]
  simp only [matrixComplexDef_208, ↓reduceIte, Fin.succ_ne_zero, Function.update_self, ne_eq, not_false_eq_true,
    Function.update_of_ne]
  have h : ∑ k : Fin g, x k.succ * (ζ k.succ - ζ 0 * τ 0 k.succ / τ 0 0 + β k.succ) =
      ∑ k : Fin g, x k.succ * (ζ k.succ + β k.succ) - ζ 0 * (∑ k : Fin g, τ 0 k.succ * x k.succ) / τ 0 0 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  ring

theorem of_matrix_complex_lem_100 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : AuxNs1421 τ)
    (a β : Fin (g + 1) → ℝ) (ζ : Fin (g + 1) → ℂ) :
    matrixComplexMultisetDef_5 0 τ a (fun j => ζ j + β j) =
      matrixComplexDef_68 τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) * cexp (2 * Real.pi * I * a 0 * β 0) *
        matrixComplexMultisetDef_5 0 (matrixComplexDef_99 τ) (Function.update a 0 (-β 0))
          (fun j => matrixComplexDef_208 τ ζ j + Function.update β 0 (a 0) j) := by
  have ht : 0 < (τ 0 0).im := by simpa using hτ.2.diag_pos (i := 0)
  have aux_sym_9449 : τ 0 0 ≠ 0 := fun h => by simp [h] at ht
  have hτ' : AuxNs1421 (matrixComplexDef_99 τ) := by
    rw [← eq_of_matrix_complex_lem_295 aux_sym_9449]
    exact of_matrix_complex_lem_95 aux_mem_lem_713 hτ
  have hL := (norm_of_matrix_complex_lem_3 0 hτ a fun j => ζ j + β j).of_norm
  have hR := (norm_of_matrix_complex_lem_3 0 hτ' (Function.update a 0 (-β 0))
    fun j => matrixComplexDef_208 τ ζ j + Function.update β 0 (a 0) j).of_norm
  unfold matrixComplexMultisetDef_5
  simp only [auxDef_3497, Multiset.map_zero, Multiset.prod_zero, one_mul] at hL hR ⊢
  rw [sum_eq_of_complex_lem_79 hL, sum_eq_of_complex_lem_79 hR, ← tsum_mul_left]
  refine tsum_congr fun n' => ?_
  obtain ⟨S, hS⟩ : ∃ S, ∑ k : Fin g, τ 0 k.succ * ((n' k : ℂ) + a k.succ) = S := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, ∑ k : Fin g, ((n' k : ℂ) + a k.succ) *
      ∑ l : Fin g, τ k.succ l.succ * ((n' l : ℂ) + a l.succ) = Q := ⟨_, rfl⟩
  obtain ⟨L, hL'⟩ : ∃ L, ∑ k : Fin g, ((n' k : ℂ) + a k.succ) * (ζ k.succ + β k.succ) = L := ⟨_, rfl⟩
  have hA : ∀ m : ℤ, aux_sym_8395 τ (fun j => ζ j + β j)
      (fun j => ((Fin.cons m n' : Fin (g + 1) → ℤ) j : ℝ) + a j) =
      cexp (Real.pi * I * Q + 2 * Real.pi * I * L) * cexp (Real.pi * I * τ 0 0 * ((m : ℂ) + a 0) ^ 2 +
        2 * Real.pi * I * ((m : ℂ) + a 0) * (S + ζ 0 + β 0)) := by
    intro m
    rw [aux_sym_8395, ← Complex.exp_add, sum_eq_of_matrix_complex_lem_5 hτ.1, sum_eq_of_complex_lem_18]
    simp only [Fin.cons_zero, Fin.cons_succ, ofReal_add, ofReal_intCast, hS, hQ, hL']
    congr 1
    ring
  have hB : ∀ m : ℤ, cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) * cexp (2 * Real.pi * I * a 0 * β 0) *
      aux_sym_8395 (matrixComplexDef_99 τ) (fun j => matrixComplexDef_208 τ ζ j + Function.update β 0 (a 0) j)
        (fun j => ((Fin.cons m n' : Fin (g + 1) → ℤ) j : ℝ) + Function.update a 0 (-β 0) j) =
      cexp (Real.pi * I * Q + 2 * Real.pi * I * L) *
        cexp (-Real.pi * I * ((m : ℂ) - (S + ζ 0 + β 0)) ^ 2 / τ 0 0 + 2 * Real.pi * I * m * a 0) := by
    intro m
    rw [aux_sym_8395, sum_eq_of_matrix_complex_lem_9 hτ.1, sum_of_matrix_complex_lem_8]
    simp only [Fin.cons_zero, Fin.cons_succ, ofReal_add, ofReal_intCast, ofReal_neg, Function.update_self, ne_eq,
      Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne, hS, hQ, hL', ← Complex.exp_add]
    congr 1
    ring
  rw [tsum_congr hA, tsum_mul_left, complex_sum_lem_35 ht (a 0)]
  simp only [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [matrixComplexDef_68]
  linear_combination (-I * τ 0 0) ^ (-(1 / 2 : ℂ)) * (hB m).symm

end aux_sym_5167.aux_sym_6953
