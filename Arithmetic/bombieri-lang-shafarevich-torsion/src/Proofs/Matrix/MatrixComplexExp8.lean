module
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private def matrixComplexDef_115 (τ : Matrix (Fin g) (Fin g) ℂ) (u w : Fin g → ℂ) : ℂ :=
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ w))

private def matrixComplexSumDef (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, matrixComplexDef_115 τ ((fun j => (n j : ℂ)) + α) w

private lemma complex_eq_of_matrix_lem_85 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : aux_sym_10374 g M) :
    aux_sym_3667 M τ z c = matrixComplexSumDef τ (fun j => ((c.1 j : ℕ) : ℂ) / M)
      (z + fun j => ((c.2 j : ℕ) : ℂ) / M) := rfl

private lemma eq_of_complex_lem_152 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u P : Fin g → ℂ) : P ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ P := by
  rw [dotProduct_mulVec, dotProduct_comm (P ᵥ* τ), ← mulVec_transpose, hτ.eq]

private lemma exp_of_matrix_complex_lem_14 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α P w : Fin g → ℂ) :
    matrixComplexSumDef τ (α + P) w =
      exp (Real.pi * I * (P ⬝ᵥ τ *ᵥ P) + 2 * Real.pi * I * (P ⬝ᵥ w)) *
        matrixComplexSumDef τ α (w + τ *ᵥ P) := by
  unfold matrixComplexSumDef
  rw [← tsum_mul_left]
  congr 1
  funext n
  rw [← add_assoc]
  unfold matrixComplexDef_115
  rw [← exp_add]
  congr 1
  generalize (fun j => (n j : ℂ)) + α = u
  simp only [add_dotProduct, dotProduct_add, mulVec_add]
  rw [eq_of_complex_lem_152 hτ u P]
  ring

private lemma complex_eq_of_matrix_lem_73 (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (k : Fin g → ℤ) :
    matrixComplexSumDef τ (α + fun j => (k j : ℂ)) w = matrixComplexSumDef τ α w := by
  unfold matrixComplexSumDef
  refine Eq.trans ?_ ((Equiv.addRight k).tsum_eq _)
  congr 1
  funext n
  refine congrArg (fun u => matrixComplexDef_115 τ u w) ?_
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

private lemma complex_exp_of_matrix_lem_29 (τ : Matrix (Fin g) (Fin g) ℂ) (α w : Fin g → ℂ)
    (l : Fin g → ℤ) :
    matrixComplexSumDef τ α (w + fun j => (l j : ℂ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (l j : ℂ))) * matrixComplexSumDef τ α w := by
  unfold matrixComplexSumDef
  rw [← tsum_mul_left]
  congr 1
  funext n
  unfold matrixComplexDef_115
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

private lemma complex_lem_53 {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (a x : ℕ) :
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

private lemma aux_lem_2746 (N K a x : ℕ) :
    (K : ℤ) ∣ (a : ℤ) - (((a + K * x) % (N * K) : ℕ) : ℤ) := by
  have h := Nat.mod_add_div (a + K * x) (N * K)
  refine ⟨N * (((a + K * x) / (N * K) : ℕ) : ℤ) - x, ?_⟩
  have h' : (((a + K * x) % (N * K) : ℕ) : ℤ) +
      N * K * (((a + K * x) / (N * K) : ℕ) : ℤ) = a + K * x := by
    exact_mod_cast h
  linear_combination -h'

private def auxDef_13283 (N K : ℕ) (aux_sym_1206 : 0 < N * K) (c : aux_sym_10374 g (N * K))
    (d : aux_sym_10374 g N) : aux_sym_10374 g (N * K) :=
  (fun j => ⟨((c.1 j : ℕ) + K * (d.1 j : ℕ)) % (N * K), Nat.mod_lt _ aux_sym_1206⟩,
    fun j => ⟨((c.2 j : ℕ) + K * (d.2 j : ℕ)) % (N * K), Nat.mod_lt _ aux_sym_1206⟩)

private lemma aux_lem_33250 {N K : ℕ} (hN : 0 < N) (aux_sym_1206 : 0 < N * K)
    (c : aux_sym_10374 g (N * K)) (d : aux_sym_10374 g N) :
    auxDef_3789 (N * K) N c (auxDef_13283 N K aux_sym_1206 c d) := by
  intro j
  rw [Nat.mul_div_cancel_left K hN]
  exact ⟨aux_lem_2746 N K _ _, aux_lem_2746 N K _ _⟩

private lemma ne_zero_of_matrix_complex_lem_5 {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (c : aux_sym_10374 g (N * K))
    (d : aux_sym_10374 g N)
    (hd : aux_sym_3667 N τ (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) d ≠ 0) :
    matrixComplexDef_138 (N * K) τ (auxDef_13283 N K (Nat.mul_pos hN hK) c d) ≠ 0 := by
  set P : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hP
  set Q : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ) with hQ
  set D : Fin g → ℂ := fun j => ((d.1 j : ℕ) : ℂ) / N with hD
  set E : Fin g → ℂ := fun j => ((d.2 j : ℕ) : ℂ) / N with hE
  set c' := auxDef_13283 N K (Nat.mul_pos hN hK) c d with hc'
  obtain ⟨k, hk⟩ : ∃ k : Fin g → ℤ,
      (fun j => ((c'.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = P + D + fun j => (k j : ℂ) :=
    ⟨fun j => -(((c.1 j + K * d.1 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact complex_lem_53 hN hK _ _⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin g → ℤ,
      (fun j => ((c'.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) = Q + E + fun j => (l j : ℂ) :=
    ⟨fun j => -(((c.2 j + K * d.2 j) / (N * K) : ℕ) : ℤ), by
      funext j
      exact complex_lem_53 hN hK _ _⟩
  rw [complex_eq_of_matrix_lem_85] at hd
  rw [matrixComplexDef_138, complex_eq_of_matrix_lem_85, zero_add, hk, hl, complex_eq_of_matrix_lem_73,
    complex_exp_of_matrix_lem_29, add_comm P D, exp_of_matrix_complex_lem_14 hτ,
    show Q + E + τ *ᵥ P = τ *ᵥ P + Q + E by abel]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _) hd)

theorem aux_lem_32780 : auxDef_10832 := by
  intro aux_sym_7047 g N M τ c hN hM hNM hτ
  obtain ⟨K, rfl⟩ := hNM
  have aux_sym_6804 : 0 < N := by omega
  have hK0 : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hM)
  obtain ⟨d, hd⟩ := Function.ne_iff.mp (aux_sym_7047 g N τ
    (τ *ᵥ (fun j => ((c.1 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) +
      fun j => ((c.2 j : ℕ) : ℂ) / ((N * K : ℕ) : ℂ)) hN hτ)
  refine ⟨auxDef_13283 N K (Nat.mul_pos aux_sym_6804 hK0) c d, aux_lem_33250 aux_sym_6804 _ c d,
    ne_zero_of_matrix_complex_lem_5 aux_sym_6804 hK0 hτ.1 c d ?_⟩
  simpa only [matrixComplexDef_77, Pi.zero_apply] using hd

end aux_sym_5167.aux_sym_6953
