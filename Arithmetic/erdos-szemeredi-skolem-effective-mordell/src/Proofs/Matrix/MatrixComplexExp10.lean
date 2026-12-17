module

public import Proofs.Measure.MeasurableMeasureIntegral17
import Proofs.Matrix.MatrixComplexExp

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

private lemma of_matrix_complex_lem_96 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (p q : Fin g → ℤ) :
    matrixComplexDef_147 τ M p q =
      aux_sym_8733 τ (fun j => (M : ℤ) * q j) (fun j => (M : ℤ) * p j) := by
  funext j
  simp only [matrixComplexDef_147, aux_sym_8733, Pi.add_apply, Int.cast_mul, Int.cast_natCast]
  ring

private lemma complex_exp_of_matrix_lem_4 {g M : ℕ} (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (u : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : aux_sym_10374 g M) :
    aux_sym_3667 M τ (u + matrixComplexDef_147 τ M p q) c =
      exp (-(Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ
            τ *ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ))) -
          2 * Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u)) *
        aux_sym_3667 M τ u c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [of_matrix_complex_lem_96, aux_lem_31008 g M τ u _ _ c hτ]
  congr 1
  set k : ℤ := ∑ j, ((c.1 j : ℕ) : ℤ) * p j - ∑ j, q j * ((c.2 j : ℕ) : ℤ) with hk
  have h₁ : ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ fun j => u j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u) + ∑ j, (q j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h₂ : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (p j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  conv_rhs => rw [← mul_one (exp _), ← exp_int_mul_two_pi_mul_I k]
  rw [← exp_add, h₁, h₂, hk]
  congr 1
  push_cast
  ring

end aux_sym_5167.aux_sym_6953

end

public section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

theorem aux_lem_7043 : matrixComplexDef_124 := by
  intro g M τ σ ε hM hτ u p q
  refine ⟨exp (-(Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ))) -
      2 * Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u)), exp_ne_zero _, ?_⟩
  funext c
  simp only [matrixComplexDef_204, Pi.smul_apply, smul_eq_mul]
  rw [complex_exp_of_matrix_lem_4 hM hτ.1, mul_left_comm]

end aux_sym_5167.aux_sym_6953

end
