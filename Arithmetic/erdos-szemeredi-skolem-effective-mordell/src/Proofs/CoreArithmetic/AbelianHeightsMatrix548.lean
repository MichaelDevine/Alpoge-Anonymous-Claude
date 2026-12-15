module
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def matrixDef_548 (τ : Matrix (Fin g) (Fin g) ℂ) (u w : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ w))

private def matrixSumMatrixDef (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, matrixDef_548 τ ((fun j => (n j : ℂ)) + α) w

private lemma core_arithmetic_eq_of_matrix_lem_790 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) :
    matrixDef_362 M τ z c = matrixSumMatrixDef τ (fun j => ((c.1 j : ℕ) : ℂ) / M)
      (z + fun j => ((c.2 j : ℕ) : ℂ) / M) := rfl

private lemma matrix_linear_eq_of_matrix_lem_204 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P : Fin g → ℂ) : P ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ P := by
  rw [dotProduct_mulVec, dotProduct_comm (P ᵥ* τ), ← mulVec_transpose, hτ.eq]

private lemma core_arithmetic_eq_of_matrix_lem_786 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α P w : Fin g → ℂ) :
    matrixSumMatrixDef τ (α + P) w =
      exp (Real.pi * I * (P ⬝ᵥ τ *ᵥ P) + 2 * Real.pi * I * (P ⬝ᵥ w)) *
        matrixSumMatrixDef τ α (w + τ *ᵥ P) := by
  unfold matrixSumMatrixDef
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [← add_assoc]
  unfold matrixDef_548
  rw [← exp_add]
  congr 1
  generalize (fun j => (n j : ℂ)) + α = u
  simp only [add_dotProduct, dotProduct_add, mulVec_add]
  rw [matrix_linear_eq_of_matrix_lem_204 hτ u P]
  ring

private lemma core_arithmetic_eq_of_matrix_lem_686 (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (k : Fin g → ℤ) :
    matrixSumMatrixDef τ (α + fun j => (k j : ℂ)) w = matrixSumMatrixDef τ α w := by
  unfold matrixSumMatrixDef
  refine Eq.trans ?_ ((Equiv.addRight k).tsum_eq _)
  congr 1
  funext n
  refine congrArg (fun u => matrixDef_548 τ u w) ?_
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

private lemma core_arithmetic_eq_of_matrix_lem_674 (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (l : Fin g → ℤ) :
    matrixSumMatrixDef τ α (w + fun j => (l j : ℂ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ))) * matrixSumMatrixDef τ α w := by
  unfold matrixSumMatrixDef
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold matrixDef_548
  have hn : ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (l j : ℂ)) = ((n ⬝ᵥ l : ℤ) : ℂ) := by
    simp [dotProduct]
  have hu : ((fun j => (n j : ℂ)) + α) ⬝ᵥ (fun j => (l j : ℂ)) =
      ((n ⬝ᵥ l : ℤ) : ℂ) + α ⬝ᵥ fun j => (l j : ℂ) := by
    rw [add_dotProduct, hn]
  rw [dotProduct_add, hu, ← exp_add]
  have key : Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ τ *ᵥ ((fun j => (n j : ℂ)) + α)) +
        2 * Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ w +
          (((n ⬝ᵥ l : ℤ) : ℂ) + α ⬝ᵥ fun j => (l j : ℂ))) =
      (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ)) +
        (Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ τ *ᵥ ((fun j => (n j : ℂ)) + α)) +
          2 * Real.pi * I * (((fun j => (n j : ℂ)) + α) ⬝ᵥ w))) +
        ((n ⬝ᵥ l : ℤ) : ℂ) * (2 * Real.pi * I) := by
    ring
  rw [key, exp_add _ ((n ⬝ᵥ l : ℤ) * (2 * Real.pi * I)), exp_int_mul_two_pi_mul_I, mul_one]

private lemma core_arithmetic_eq_lem_3760 {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (a x : ℕ) :
    (((a + K * x) % (N * K) : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) =
      (a : ℂ) / ((N * K : ℕ) : ℂ) + (x : ℂ) / N +
        (((-(((a + K * x) / (N * K) : ℕ) : ℤ)) : ℤ) : ℂ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  generalize (a + K * x) / (N * K) = q at h ⊢
  have hc : (((a + K * x) % (N * K) : ℕ) : ℂ) = a + K * x - (N * K : ℂ) * (q : ℂ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [hc, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
  field_simp
  ring

private lemma core_arithmetic_dvd_lem_6 (N K a x : ℕ) :
    (K : ℤ) ∣ (a : ℤ) - (((a + K * x) % (N * K) : ℕ) : ℤ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  refine ⟨N * (((a + K * x) / (N * K) : ℕ) : ℤ) - x, ?_⟩
  have h' : (((a + K * x) % (N * K) : ℕ) : ℤ) +
      N * K * (((a + K * x) / (N * K) : ℕ) : ℤ) = a + K * x := by
    exact_mod_cast h
  linear_combination -h'

private def coreArithmeticDef_2742 (N K : ℕ) (val_fld_532 : 0 < N * K) (c : CoreArithmeticNs3768 g (N * K))
    (d : CoreArithmeticNs3768 g N) : CoreArithmeticNs3768 g (N * K) :=
  (fun j => ⟨((c.1 j : ℕ) + K * (d.1 j : ℕ)) % (N * K), Nat.mod_lt _ val_fld_532⟩,
    fun j => ⟨((c.2 j : ℕ) + K * (d.2 j : ℕ)) % (N * K), Nat.mod_lt _ val_fld_532⟩)

private lemma core_arithmetic_prop_lem_3950 {N K : ℕ} (hN : 0 < N) (val_fld_532 : 0 < N * K)
    (c : CoreArithmeticNs3768 g (N * K)) (d : CoreArithmeticNs3768 g N) :
    IsMatrixLinearDvdPred2 (N * K) N c (coreArithmeticDef_2742 N K val_fld_532 c d) := by
  intro j
  rw [Nat.mul_div_cancel_left K hN]
  exact ⟨core_arithmetic_dvd_lem_6 N K _ _, core_arithmetic_dvd_lem_6 N K _ _⟩

private lemma core_arithmetic_ne_zero_of_matrix_lem_6 {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (c : CoreArithmeticNs3768 g (N * K))
    (d : CoreArithmeticNs3768 g N)
    (hd : matrixDef_362 N τ (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) d ≠ 0) :
    matrixDef_668 (N * K) τ (coreArithmeticDef_2742 N K (Nat.mul_pos hN hK) c d) ≠ 0 := by
  set P : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hP
  set Q : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hQ
  set D : Fin g → ℂ := fun j => ((d.1 j : ℕ) : ℂ) / N with hD
  set E : Fin g → ℂ := fun j => ((d.2 j : ℕ) : ℂ) / N with hE
  set c' := coreArithmeticDef_2742 N K (Nat.mul_pos hN hK) c d with hc'
  obtain ⟨k, hk⟩ : ∃ k : Fin g → ℤ,
      (fun j => ((c'.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = P + D + fun j => (k j : ℂ) :=
    ⟨fun j => -(((c.1 j + K * d.1 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact core_arithmetic_eq_lem_3760 hN hK _ _⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin g → ℤ,
      (fun j => ((c'.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = Q + E + fun j => (l j : ℂ) :=
    ⟨fun j => -(((c.2 j + K * d.2 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact core_arithmetic_eq_lem_3760 hN hK _ _⟩
  rw [core_arithmetic_eq_of_matrix_lem_790] at hd
  rw [matrixDef_668, core_arithmetic_eq_of_matrix_lem_790, zero_add, hk, hl, core_arithmetic_eq_of_matrix_lem_686,
    core_arithmetic_eq_of_matrix_lem_674, add_comm P D, core_arithmetic_eq_of_matrix_lem_786 hτ,
    show Q + E + τ *ᵥ P = τ *ᵥ P + Q + E by abel]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _) hd)

theorem core_arithmetic_eq_lem_25292 : IsMatrixLinearEqPred1530 := by
  intro abelianHeightsDef_556 g N M τ c hN hM hNM hτ
  obtain ⟨K, rfl⟩ := hNM
  have val_fld_4070 : 0 < N := by omega
  have hK0 : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  obtain ⟨d, hd⟩ := Function.ne_iff.mp (abelianHeightsDef_556 g N τ
    (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) hN hτ)
  refine ⟨coreArithmeticDef_2742 N K (Nat.mul_pos val_fld_4070 hK0) c d, core_arithmetic_prop_lem_3950 val_fld_4070 _ c d,
    core_arithmetic_ne_zero_of_matrix_lem_6 val_fld_4070 hK0 hτ.1 c d ?_⟩
  simpa only [matrixMatrixDef_128, Pi.zero_apply] using hd

end Arithmetic2.AbelianHeights
