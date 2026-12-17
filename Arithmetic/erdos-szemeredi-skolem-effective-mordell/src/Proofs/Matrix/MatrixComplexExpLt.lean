module
public import Proofs.Matrix.MatrixComplex6
public import Proofs.Matrix.MatrixComplexExp

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem aux_lt_lem_324 {a M s : ℕ} (ha : a < M) (hs : s < 2) : a + M * s < 2 * M := by
  interval_cases s <;> omega

private def auxDef_7792 (M : ℕ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M)
    (hb : ∀ j, b j < M) (c : aux_sym_10374 g 2) : aux_sym_10374 g (2 * M) :=
  (fun j => ⟨a j + M * (c.1 j : ℕ), aux_lt_lem_324 (ha j) (c.1 j).isLt⟩,
    fun j => ⟨b j + M * (c.2 j : ℕ), aux_lt_lem_324 (hb j) (c.2 j).isLt⟩)

private theorem of_matrix_complex_lem_22 (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm)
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

private theorem complex_exp_of_matrix_lem_17 (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M)
    (c : aux_sym_10374 g 2) :
    aux_sym_3667 (2 * M) τ z (auxDef_7792 M a b ha hb c) =
      exp (Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ τ *ᵥ fun j => (a j : ℂ) / (2 * M)) +
          2 * Real.pi * I * ((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ
            (z + ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2)))) *
        aux_sym_3667 2 τ (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          fun j => (b j : ℂ) / (2 * M)) c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold aux_sym_3667
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add]
  have aux_sym_6589 : (fun j => (n j : ℂ) + (((auxDef_7792 M a b ha hb c).1 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) +
        fun j => (a j : ℂ) / (2 * M) := by
    funext j
    simp only [auxDef_7792, Pi.add_apply]
    push_cast
    field_simp
    ring
  have hw : (fun j => z j + (((auxDef_7792 M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [auxDef_7792, Pi.add_apply]
    push_cast
    field_simp
  have aux_sym_5848 : (fun j => (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
      fun j => (b j : ℂ) / (2 * M)) j + ((c.2 j : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) +
          ((fun j => (b j : ℂ) / (2 * M)) + fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  simp only []
  rw [aux_sym_6589, hw, aux_sym_5848, of_matrix_complex_lem_22 τ hτ]

private theorem complex_of_matrix_lem_48 (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    aux_sym_8733 τ (fun j => k * p j) (fun j => k * q j) = (k : ℂ) • aux_sym_8733 τ p q := by
  ext i
  simp only [aux_sym_8733, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    Int.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private def matrixComplexDef_83 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) : ℂ :=
  -(Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((2 * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ z) +
    2 * Real.pi * I * (((fun j => (a j : ℂ) / (2 * M)) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) -
      (fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => (b j : ℂ) / (2 * M))

private theorem complex_sum_lem_44 (p : Fin g → ℤ) (t : Fin g → Fin 2) :
    ((fun j => ((2 * p j : ℤ) : ℂ)) ⬝ᵥ fun j => ((t j : ℕ) : ℂ) / 2) =
      ((∑ j, p j * ((t j : ℕ) : ℤ) : ℤ) : ℂ) := by
  simp only [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem exp_of_matrix_complex_lem_6 (M : ℕ) (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M) (c : aux_sym_10374 g 2) :
    aux_sym_3667 (2 * M) τ (z + aux_sym_8733 τ (fun j => 2 * p j) (fun j => 2 * q j))
        (auxDef_7792 M a b ha hb c) =
      exp (matrixComplexDef_83 M τ z p q a b) *
        aux_sym_3667 (2 * M) τ z (auxDef_7792 M a b ha hb c) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [aux_lem_31008 g (2 * M) τ z _ _ _ hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have h1 : (fun j => z j + (((auxDef_7792 M a b ha hb c).2 j : ℕ) : ℂ) /
      ((2 * M : ℕ) : ℂ)) = z + ((fun j => (b j : ℂ) / (2 * M)) +
        fun j => ((c.2 j : ℕ) : ℂ) / 2) := by
    funext j
    simp only [auxDef_7792, Pi.add_apply]
    push_cast
    field_simp
  have h2 : (fun j => (((auxDef_7792 M a b ha hb c).1 j : ℕ) : ℂ) / ((2 * M : ℕ) : ℂ)) =
      (fun j => (a j : ℂ) / (2 * M)) + fun j => ((c.1 j : ℕ) : ℂ) / 2 := by
    funext j
    simp only [auxDef_7792, Pi.add_apply]
    push_cast
    field_simp
  have h3 : ((fun j => ((c.1 j : ℕ) : ℂ) / 2) ⬝ᵥ fun j => ((2 * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    rw [dotProduct_comm, complex_sum_lem_44]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  simp only [dotProduct_add, add_dotProduct, complex_sum_lem_44, h3, matrixComplexDef_83]
  push_cast
  ring

public theorem aux_lem_11248 : auxDef_492 := by
  intro aux_sym_2643 h_step_25364 g N τ z z' hN hN2 hτ h_step_1732
  obtain ⟨M, rfl⟩ := hN2
  have hM : 0 < M := by omega
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨κ, h_step_18868, hκ⟩ := h_step_1732
  have h_step_46623 : ∀ c, aux_sym_3667 (2 * M) τ z' c = κ * aux_sym_3667 (2 * M) τ z c :=
    fun c => congrFun hκ c
  have h0 : ∀ (w : Fin g → ℂ) (c : aux_sym_10374 g 2),
      aux_sym_3667 (2 * M) τ w (auxDef_7792 M 0 0 (fun _ => hM) (fun _ => hM) c) =
        aux_sym_3667 2 τ w c := by
    intro w c
    rw [complex_exp_of_matrix_lem_17 M hM τ hτ.1 w 0 0 _ _ c]
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div]
    rw [show (fun _ : Fin g => (0 : ℂ)) = 0 from rfl]
    simp
  obtain ⟨p, q, hz'⟩ := aux_sym_2643 g τ z z' hτ ⟨κ, h_step_18868, funext fun c => by
    simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul]
    rw [← h0, ← h0, h_step_46623]⟩
  have h_step_6662 : z' = z + aux_sym_8733 τ (fun j => 2 * p j) (fun j => 2 * q j) := by
    rw [hz', complex_of_matrix_lem_48]
    norm_num
  have h_step_7752 : ∀ (a b : Fin g → ℕ) (ha : ∀ j, a j < M) (hb : ∀ j, b j < M),
      exp (matrixComplexDef_83 M τ z p q a b) = κ := by
    intro a b ha hb
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (h_step_25364 g 2 τ
      (z + τ *ᵥ (fun j => (a j : ℂ) / (2 * M)) + fun j => (b j : ℂ) / (2 * M))
      two_pos dvd_rfl hτ)
    have aux_sym_8036 : aux_sym_3667 (2 * M) τ z (auxDef_7792 M a b ha hb c) ≠ 0 := by
      rw [complex_exp_of_matrix_lem_17 M hM τ hτ.1 z a b ha hb c]
      exact mul_ne_zero (Complex.exp_ne_zero _) hc
    have := h_step_46623 (auxDef_7792 M a b ha hb c)
    rw [h_step_6662, exp_of_matrix_complex_lem_6 M hM τ hτ.1 z p q a b ha hb c] at this
    exact mul_right_cancel₀ aux_sym_8036 this
  have aux_sym_2075 : ∀ j, (∃ m : ℤ, q j = M * m) ∧ ∃ m : ℤ, p j = M * m := by
    intro j
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · have ha : ∀ i, (Pi.single j 1 : Fin g → ℕ) i < M := fun i => by
        rcases eq_or_ne i j with rfl | hij
        · simpa using h1
        · simpa [hij] using hM
      have e0 := h_step_7752 0 0 (fun _ => hM) (fun _ => hM)
      have e1 := h_step_7752 _ 0 ha (fun _ => hM)
      have e2 := h_step_7752 0 _ (fun _ => hM) ha
      rw [← e0, Complex.exp_eq_exp_iff_exists_int] at e1 e2
      obtain ⟨m1, hm1⟩ := e1
      obtain ⟨aux_sym_1112, aux_sym_3668⟩ := e2
      simp only [matrixComplexDef_83] at hm1 aux_sym_3668
      have aux_sym_1386 : ((fun i => ((Pi.single j 1 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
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
      have h_step_18726 : ((fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) ⬝ᵥ
          fun i => ((2 * q i : ℤ) : ℂ)) = 0 := by
        simp [dotProduct]
      have aux_sym_10234 : ((fun i => ((2 * p i : ℤ) : ℂ)) ⬝ᵥ
          fun i => ((0 : Fin g → ℕ) i : ℂ) / (2 * M)) = 0 := by
        simp [dotProduct]
      rw [aux_sym_1386, h_step_18726, aux_sym_10234] at hm1
      rw [hp1, h_step_18726, aux_sym_10234] at aux_sym_3668
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have aux_sym_5336 : (q j : ℂ) / M = m1 := mul_left_cancel₀ hpi (by linear_combination hm1)
      have aux_sym_5555 : (p j : ℂ) / M = -aux_sym_1112 := mul_left_cancel₀ hpi (by linear_combination -aux_sym_3668)
      rw [div_eq_iff hM'] at aux_sym_5336 aux_sym_5555
      refine ⟨⟨m1, ?_⟩, ⟨-aux_sym_1112, ?_⟩⟩
      · exact_mod_cast (by rw [aux_sym_5336]; ring : (q j : ℂ) = M * m1)
      · exact_mod_cast (by rw [aux_sym_5555]; push_cast; ring : (p j : ℂ) = M * (-aux_sym_1112 : ℤ))
    · obtain rfl : M = 1 := by omega
      exact ⟨⟨q j, by simp⟩, ⟨p j, by simp⟩⟩
  choose q' hq' using fun j => (aux_sym_2075 j).1
  choose p' hp' using fun j => (aux_sym_2075 j).2
  refine ⟨p', q', ?_⟩
  rw [hz', show p = fun j => (M : ℤ) * p' j from funext hp',
    show q = fun j => (M : ℤ) * q' j from funext hq', complex_of_matrix_lem_48, smul_smul,
    show ((2 * M : ℕ) : ℂ) = 2 * ((M : ℤ) : ℂ) by push_cast; ring]

end aux_sym_5167.aux_sym_6953
