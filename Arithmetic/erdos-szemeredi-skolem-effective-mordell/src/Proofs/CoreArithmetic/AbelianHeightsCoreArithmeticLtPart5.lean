module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred238
public import Proofs.CoreArithmetic.AbelianHeightsMatrix738

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem core_arithmetic_lt_lem_196 {a M s : ℕ} (ha : a < M) (hs : s < 2) : a + M * s < 2 * M := by
  interval_cases s <;> omega

private def coreArithmeticDef_1644 (M : ℕ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M)
    (hb : ∀ j, b j < M) (c : CoreArithmeticNs3768 g 2) : CoreArithmeticNs3768 g (2 * M) :=
  (fun j => ⟨a j + M * (c.1 j : ℕ), core_arithmetic_lt_lem_196 (ha j) (c.1 j).isLt⟩,
    fun j => ⟨b j + M * (c.2 j : ℕ), core_arithmetic_lt_lem_196 (hb j) (c.2 j).isLt⟩)

private theorem core_arithmetic_eq_of_matrix_lem_182 (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm)
    (u α z γ : Fin g → ℂ) :
    Real.pi * I * ((u + α) ⬝ᵥ τ *ᵥ (u + α)) + 2 * Real.pi * I * ((u + α) ⬝ᵥ (z + γ)) =
      (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + γ))) +
      (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + τ *ᵥ α + γ))) := by
  have h1 : α ᵥ* τ = τ *ᵥ α := by rw [← vecMul_transpose, hτ.eq]
  have hsym : α ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α := by
    rw [dotProduct_mulVec, h1, dotProduct_comm]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym]
  ring

private theorem core_arithmetic_eq_of_matrix_lem_348 (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M)
    (c : CoreArithmeticNs3768 g 2) :
    matrixDef_362 (2 * M) τ z (coreArithmeticDef_1644 M a b ha hb c) =
      exp (Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ τ *ᵥ fun j => (a j : ℂ) / (2 * M)) +
          2 * Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ
            (z + ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2)))) *
        matrixDef_362 2 τ (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          fun j => (b j : ℂ) / (2 * M)) c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold matrixDef_362
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add]
  have core_arithmetic_eq_lem_15176 : (fun j => (n j : ℂ) + (((coreArithmeticDef_1644 M a b ha hb c).1 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) +
        fun j => (a j : ℂ) / (2 * M) := by
    funext j
    simp only [coreArithmeticDef_1644, Pi.add_apply]
    push_cast
    field_simp
    ring
  have hw : (fun j => z j + (((coreArithmeticDef_1644 M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [coreArithmeticDef_1644, Pi.add_apply]
    push_cast
    field_simp
  have core_arithmetic_exists_lem_718 : (fun j => (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
      fun j => (b j : ℂ) / (2 * M)) j + ((c.2 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  simp only []
  rw [core_arithmetic_eq_lem_15176, hw, core_arithmetic_exists_lem_718, core_arithmetic_eq_of_matrix_lem_182 τ hτ]

private theorem polynomial_rings_eq_of_matrix_lem_100 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    matrixMatrixDef_236 τ (fun j => k * p j) (fun j => k * q j) = (k : ℂ) • matrixMatrixDef_236 τ p q := by
  ext i
  simp only [matrixMatrixDef_236, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Int.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private def matrixDef_418 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) : ℂ :=
  -(Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((2 * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ z) +
    2 * Real.pi * I * (((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) -
      (fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => (b j : ℂ) / (2 * M))

private theorem sum_eq_lem_2640 (p : Fin g → ℤ) (t : Fin g → Fin 2) :
    ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => ((t j : ℕ) : ℂ) / 2) =
      ((∑ j, p j * ((t j : ℕ) : ℤ) : ℤ) : ℂ) := by
  simp only [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem core_arithmetic_eq_of_matrix_lem_432 (M : ℕ) (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M) (c : CoreArithmeticNs3768 g 2) :
    matrixDef_362 (2 * M) τ (z + matrixMatrixDef_236 τ (fun j => 2 * p j) (fun j => 2 * q j))
        (coreArithmeticDef_1644 M a b ha hb c) =
      exp (matrixDef_418 M τ z p q a b) *
        matrixDef_362 (2 * M) τ z (coreArithmeticDef_1644 M a b ha hb c) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [core_arithmetic_eq_lem_23976 g (2 * M) τ z _ _ _ hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have h1 : (fun j => z j + (((coreArithmeticDef_1644 M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [coreArithmeticDef_1644, Pi.add_apply]
    push_cast
    field_simp
  have h2 : (fun j => (((coreArithmeticDef_1644 M a b ha hb c).1 j : ℕ) : ℂ) / ((2 * M : ℕ) : ℂ)) =
      (fun j => (a j : ℂ) / (2 * M)) + fun j => ((c.1 j : ℕ) : ℂ) / 2 := by
    funext j
    simp only [coreArithmeticDef_1644, Pi.add_apply]
    push_cast
    field_simp
  have h3 : ((fun j => ((c.1 j : ℕ) : ℂ) / 2) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    rw [dotProduct_comm, sum_eq_lem_2640]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  simp only [dotProduct_add, add_dotProduct, sum_eq_lem_2640, h3, matrixDef_418]
  push_cast
  ring

public theorem core_arithmetic_eq_lem_8680 : IsCoreArithmeticEqPred72 := by
  intro polynomialRingsDef_310 h_step_hyp_28710 g N τ z z' hN hN2 hτ h_step_hyp_2004
  obtain ⟨M, rfl⟩ := hN2
  have hM : 0 < M := by omega
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨κ, h_le_hyp_5262, hκ⟩ := h_step_hyp_2004
  have h_step_hyp_52656 : ∀ c, matrixDef_362 (2 * M) τ z' c = κ * matrixDef_362 (2 * M) τ z c :=
    fun c => congrFun hκ c
  have h0 : ∀ (w : Fin g → ℂ) (c : CoreArithmeticNs3768 g 2),
      matrixDef_362 (2 * M) τ w (coreArithmeticDef_1644 M 0 0 (fun _ => hM) (fun _ => hM) c) =
        matrixDef_362 2 τ w c := by
    intro w c
    rw [core_arithmetic_eq_of_matrix_lem_348 M hM τ hτ.1 w 0 0 _ _ c]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div]
    rw [show (fun _ : Fin g => (0 : ℂ)) = 0 from rfl]
    simp
  obtain ⟨p, q, hz'⟩ := polynomialRingsDef_310 g τ z z' hτ ⟨κ, h_le_hyp_5262, funext fun c => by
    simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul]
    rw [← h0, ← h0, h_step_hyp_52656]⟩
  have h_step_hyp_7594 : z' = z + matrixMatrixDef_236 τ (fun j => 2 * p j) (fun j => 2 * q j) := by
    rw [hz', polynomial_rings_eq_of_matrix_lem_100]
    norm_num
  have h_mem_hyp_634 : ∀ (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M),
      exp (matrixDef_418 M τ z p q a b) = κ := by
    intro a b ha hb
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (h_step_hyp_28710 g 2 τ
      (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) + fun j => (b j : ℂ) / (2 * M))
      two_pos dvd_rfl hτ)
    have coeff_ne_zero_of_val_lem : matrixDef_362 (2 * M) τ z (coreArithmeticDef_1644 M a b ha hb c) ≠ 0 := by
      rw [core_arithmetic_eq_of_matrix_lem_348 M hM τ hτ.1 z a b ha hb c]
      exact mul_ne_zero (Complex.exp_ne_zero _) hc
    have := h_step_hyp_52656 (coreArithmeticDef_1644 M a b ha hb c)
    rw [h_step_hyp_7594, core_arithmetic_eq_of_matrix_lem_432 M hM τ hτ.1 z p q a b ha hb c] at this
    exact mul_right_cancel₀ coeff_ne_zero_of_val_lem this
  have log_height_le_lem_26 : ∀ j, (∃ m : ℤ, q j = M * m) ∧ ∃ m : ℤ, p j = M * m := by
    intro j
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · have ha : ∀ i, (Pi.single j 1 : Fin g → ℕ) i < M := fun i => by
        rcases eq_or_ne i j with rfl | hij
        · simpa using h1
        · simpa [hij] using hM
      have e0 := h_mem_hyp_634 0 0 (fun _ => hM) (fun _ => hM)
      have e1 := h_mem_hyp_634 _ 0 ha (fun _ => hM)
      have e2 := h_mem_hyp_634 0 _ (fun _ => hM) ha
      rw [← e0, Complex.exp_eq_exp_iff_exists_int] at e1 e2
      obtain ⟨m1, hm1⟩ := e1
      obtain ⟨log_sum_prod_exists_lem, matrix_linear_eq_zero_lem_508⟩ := e2
      simp only [matrixDef_418] at hm1 matrix_linear_eq_zero_lem_508
      have polynomial_rings_eq_lem_774 : ((fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = q j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have hp1 : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) = p j / M := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
        simp only [Pi.single_eq_same]
        push_cast
        field_simp
      have h_step_hyp_21172 : ((fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = 0 := by
        simp [dotProduct]
      have matrix_linear_eq_lem_13028 : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) = 0 := by
        simp [dotProduct]
      rw [polynomial_rings_eq_lem_774, h_step_hyp_21172, matrix_linear_eq_lem_13028] at hm1
      rw [hp1, h_step_hyp_21172, matrix_linear_eq_lem_13028] at matrix_linear_eq_zero_lem_508
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have linear_recurrence_eq_lem_486 : (q j : ℂ) / M = m1 := mul_left_cancel₀ hpi (by linear_combination hm1)
      have linear_recurrence_eq_lem_500 : (p j : ℂ) / M = -log_sum_prod_exists_lem := mul_left_cancel₀ hpi (by linear_combination -matrix_linear_eq_zero_lem_508)
      rw [div_eq_iff hM'] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
      refine ⟨⟨m1, ?_⟩, ⟨-log_sum_prod_exists_lem, ?_⟩⟩
      · exact_mod_cast (by rw [linear_recurrence_eq_lem_486]; ring : (q j : ℂ) = M * m1)
      · exact_mod_cast (by rw [linear_recurrence_eq_lem_500]; push_cast; ring : (p j : ℂ) = M * (-log_sum_prod_exists_lem : ℤ))
    · obtain rfl : M = 1 := by omega
      exact ⟨⟨q j, by simp⟩, ⟨p j, by simp⟩⟩
  choose q' hq' using fun j => (log_height_le_lem_26 j).1
  choose p' hp' using fun j => (log_height_le_lem_26 j).2
  refine ⟨p', q', ?_⟩
  rw [hz', show p = fun j => (M : ℤ) * p' j from funext hp',
    show q = fun j => (M : ℤ) * q' j from funext hq', polynomial_rings_eq_of_matrix_lem_100, smul_smul,
    show ((2 * M : ℕ) : ℂ) = 2 * ((M : ℤ) : ℂ) by push_cast; ring]

end Arithmetic2.AbelianHeights
