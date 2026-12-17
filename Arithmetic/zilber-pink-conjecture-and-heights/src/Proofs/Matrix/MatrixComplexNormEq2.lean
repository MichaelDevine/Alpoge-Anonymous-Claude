module
public import Proofs.Matrix.MatrixComplexNorm4
public import Proofs.Matrix.MatrixComplexDerivEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem complex_eq_of_matrix_lem_100 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) :
    matrixComplexDef_138 M τ c = matrixComplexMultisetDef_5 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196, matrixComplexMultisetDef_6]
  congr 1
  funext j
  simp

private theorem aux_le_lem_2450 {M' x : ℕ} (hM' : 0 < M') (hx : x % (2 * M') = M') (n : ℤ) :
    1 / 4 ≤ |(n : ℝ) + (x : ℝ) / ((4 * M' : ℕ) : ℝ)| := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 * M' * q + M' :=
    ⟨x / (2 * M'), by have := Nat.div_add_mod x (2 * M'); omega⟩
  have hM : (0 : ℝ) < M' := by exact_mod_cast hM'
  have key : (n : ℝ) + ((2 * M' * q + M' : ℕ) : ℝ) / ((4 * M' : ℕ) : ℝ) =
      ((4 * n + 2 * q + 1 : ℤ) : ℝ) / 4 := by
    push_cast
    field_simp
    ring
  have h1 : (1 : ℤ) ≤ |4 * n + 2 * (q : ℤ) + 1| := Int.one_le_abs (by omega)
  have h2 : (1 : ℝ) ≤ |((4 * n + 2 * q + 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast h1
  rw [key, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem matrix_complex_le_lem_6 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1503 c τ → ‖matrixComplexDef_138 M τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := matrix_complex_le_of_multiset_lem (0 : Multiset (Fin g)) hc
  refine ⟨max C 0, fun M τ hτ => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun x => ?_⟩
  rw [complex_eq_of_matrix_lem_100]
  exact (hC τ hτ _ _).trans (le_max_left _ _)

theorem matrix_complex_le_lem_20 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
      ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, AuxNs5505 σ →
        ‖matrixComplexProdDef_3 M τ σ‖ ≤ C * Real.exp (-c' * matrixComplexSumDef_3 τ) := by
  obtain ⟨C₀, hC₀⟩ := matrix_complex_le_lem_6 g hc
  obtain ⟨C₁, c', hc', hC₁⟩ := matrix_complex_le_lem_8 g hc
  set K := max C₀ 1
  refine ⟨C₁ * K ^ Fintype.card (aux_sym_10374 g 2), c', hc', fun M hM aux_sym_2075 τ hτ σ hσ => ?_⟩
  obtain ⟨M', rfl⟩ := aux_sym_2075
  have hM' : 0 < M' := by omega
  set s₀ : aux_sym_10374 g 2 := (fun _ => 1, fun _ => 0)
  have h₀ : ‖matrixComplexDef_138 (4 * M') τ (σ s₀)‖ ≤ C₁ * Real.exp (-c' * matrixComplexSumDef_3 τ) := by
    rw [complex_eq_of_matrix_lem_100]
    refine hC₁ τ hτ _ _ fun j n => ?_
    have h := (hσ s₀ j).1
    rw [show ((s₀.1 j : Fin 2) : ℕ) = 1 from rfl, show 4 * M' / 2 = 2 * M' by omega,
      show 4 * M' / 4 = M' by omega, one_mul] at h
    exact aux_le_lem_2450 hM' h n
  have h₁ : ∀ s, ‖matrixComplexDef_138 (4 * M') τ (σ s)‖ ≤ K := fun s =>
    ((norm_le_pi_norm (matrixComplexDef_138 (4 * M') τ) (σ s)).trans (hC₀ _ τ hτ)).trans (le_max_left _ _)
  have h_step_12352 : ∏ s ∈ Finset.univ.erase s₀, ‖matrixComplexDef_138 (4 * M') τ (σ s)‖ ≤
      K ^ Fintype.card (aux_sym_10374 g 2) :=
    calc _ ≤ ∏ _s ∈ Finset.univ.erase s₀, K :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => h₁ s
      _ = K ^ (Finset.univ.erase s₀).card := Finset.prod_const K
      _ ≤ K ^ Fintype.card (aux_sym_10374 g 2) :=
          pow_le_pow_right₀ (le_max_right _ _) (Finset.card_erase_le.trans_eq Finset.card_univ)
  rw [matrixComplexProdDef_3, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  calc _ ≤ C₁ * Real.exp (-c' * matrixComplexSumDef_3 τ) * K ^ Fintype.card (aux_sym_10374 g 2) :=
        mul_le_mul h₀ h_step_12352 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h₀)
    _ = _ := by ring

end aux_sym_5167.aux_sym_6953
