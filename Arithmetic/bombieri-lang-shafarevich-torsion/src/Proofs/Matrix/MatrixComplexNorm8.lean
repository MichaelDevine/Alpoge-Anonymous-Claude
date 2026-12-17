module
public import Proofs.Matrix.MatrixComplexFinset4
public import Proofs.Matrix.MatrixComplexContinuous2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem prod_lem_21 {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, h_step_31604⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 h_step_31604]
      exact (summable_mul_of_summable_norm h0 h_step_31604).hasSum
    have hs := Summable.mul_norm h0 h_step_31604
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have aux_sym_8200 : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have h_step_55675 : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext aux_sym_8200
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (aux_sym_8200 p)
    exact ⟨e.hasSum_iff.mp (h_step_55675 ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

theorem prod_of_matrix_complex_lem_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => ∏ i, aux_sym_8395 τ (z i) fun j => n i j + a i j)
      (matrixComplexMultisetDef 0 τ a z) := by
  have h := (prod_lem_21 4 (fun i (n : Fin g → ℤ) => aux_sym_8395 τ (z i) fun j => n j + a i j)
    fun i => (norm_of_matrix_complex_lem_3 0 hτ (a i) (z i)).congr fun n => by simp [auxDef_3497]).1
  convert h using 1
  simp only [matrixComplexMultisetDef, matrixComplexMultisetDef_5, auxDef_3497, Pi.zero_apply, Multiset.map_zero, Multiset.prod_zero,
    one_mul]

private theorem complex_sum_of_matrix_lem (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ) :
    ∑ i, (fun j => ((∑ k, matrixDef_286 i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        τ *ᵥ (fun j => ((∑ k, matrixDef_286 i k * v k j : ℝ) : ℂ)) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v i j : ℂ) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  simp [Fin.sum_univ_four, matrixDef_286]
  ring

private theorem complex_sum_lem_30 (v : Fin 4 → Fin g → ℝ) (w : Fin 4 → Fin g → ℂ) :
    ∑ i, (fun j => ((∑ k, matrixDef_286 i k * v k j : ℝ) : ℂ)) ⬝ᵥ
        (fun j => ∑ k, (matrixDef_286 i k : ℂ) * w k j) =
      ∑ i, (fun j => (v i j : ℂ)) ⬝ᵥ w i := by
  simp only [dotProduct]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  simp [Fin.sum_univ_four, matrixDef_286]
  ring

private theorem complex_sum_of_matrix_lem_4 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin 4 → Fin g → ℝ)
    (w : Fin 4 → Fin g → ℂ) :
    ∏ i, aux_sym_8395 τ (fun j => ∑ k, (matrixDef_286 i k : ℂ) * w k j)
        (fun j => ∑ k, matrixDef_286 i k * v k j) =
      ∏ i, aux_sym_8395 τ (w i) (v i) := by
  simp only [aux_sym_8395, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, complex_sum_of_matrix_lem,
    complex_sum_lem_30]

private theorem complex_exp_of_matrix_lem_28 (τ : Matrix (Fin g) (Fin g) ℂ) (z c : Fin g → ℂ) (u : Fin g → ℝ) :
    aux_sym_8395 τ (z + c) u =
      aux_sym_8395 τ z u * exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ c)) := by
  rw [aux_sym_8395, aux_sym_8395, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private theorem complex_sum_of_matrix_lem_6 (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (α β : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) :
    complexExpSumDef_2 a β *
        ∏ i, aux_sym_8395 τ (complexSumDef_6 z β i) (fun j => (m i j : ℝ) + sumDef_167 a α i j) =
      ((2 : ℂ) ^ g)⁻¹ * ((-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        ∏ i, aux_sym_8395 τ (fun j => ∑ k, (matrixDef_286 i k : ℂ) * z k j)
          (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, matrixDef_286 i k * a k j)) := by
  have h_step_21392 : ∀ i, complexSumDef_6 z β i =
      (fun j => ∑ k, (matrixDef_286 i k : ℂ) * z k j) + fun j => ((β j : ℕ) : ℂ) / 2 := fun i => rfl
  have hshift : ∀ i, (fun j => (m i j : ℝ) + sumDef_167 a α i j) =
      fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, matrixDef_286 i k * a k j :=
    fun i => funext fun j => by rw [sumDef_167]; ring
  simp only [h_step_21392, hshift, complex_exp_of_matrix_lem_28, Finset.prod_mul_distrib, ← Complex.exp_sum,
    complexExpSumDef_2]
  rw [show ∀ X P Y : ℂ, ((2 : ℂ) ^ g)⁻¹ * exp X * (P * exp Y) = ((2 : ℂ) ^ g)⁻¹ * (exp (X + Y) * P) from
    fun X P Y => by rw [Complex.exp_add]; ring]
  have h_step_56076 : (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) =
      exp (((∑ j, ((β j : ℕ) : ℤ) * ((α j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) +
        ((∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j : ℤ) : ℂ) * (Real.pi * I)) := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      one_mul]
  rw [h_step_56076]
  congr 3
  simp only [dotProduct, Fin.sum_univ_four]
  push_cast
  simp [matrixDef_286]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_eq_of_matrix_complex_lem_34 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) :
    matrixComplexMultisetDef 0 τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      complexExpSumDef_2 a β * matrixComplexMultisetDef 0 τ (sumDef_167 a α) (complexSumDef_6 z β) := by
  have hF : ∀ α : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      ∏ i, aux_sym_8395 τ (fun j => ∑ k, (matrixDef_286 i k : ℂ) * z k j)
        (fun j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 + ∑ k, matrixDef_286 i k * a k j) := fun α =>
    (prod_of_matrix_complex_lem_2 hτ (fun i j => ((α j : ℕ) : ℝ) / 2 + ∑ k, matrixDef_286 i k * a k j)
      fun i j => ∑ k, (matrixDef_286 i k : ℂ) * z k j).summable.congr fun m =>
        Finset.prod_congr rfl fun i _ => by
          congr 1
          funext j
          ring
  have key := complex_sum_lem_19 (fun x => ∏ i, aux_sym_8395 τ (fun j => ∑ k, (matrixDef_286 i k : ℂ) * z k j)
    fun j => x i j + ∑ k, matrixDef_286 i k * a k j) hF
  beta_reduce at key
  rw [← (prod_of_matrix_complex_lem_2 hτ a z).tsum_eq]
  calc ∑' n : Fin 4 → Fin g → ℤ, ∏ i, aux_sym_8395 τ (z i) (fun j => (n i j : ℝ) + a i j)
      = ∑' n : Fin 4 → Fin g → ℤ, ∏ i, aux_sym_8395 τ (fun j => ∑ k, (matrixDef_286 i k : ℂ) * z k j)
          (fun j => ∑ k, matrixDef_286 i k * (n k j : ℝ) + ∑ k, matrixDef_286 i k * a k j) :=
        tsum_congr fun n =>
          (complex_sum_of_matrix_lem_4 τ (fun i j => (n i j : ℝ) + a i j) z).symm.trans
            (Finset.prod_congr rfl fun i _ => by
              congr 1
              funext j
              simp only [mul_add, Finset.sum_add_distrib])
    _ = _ := key
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← (prod_of_matrix_complex_lem_2 hτ _ _).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun m => (complex_sum_of_matrix_lem_6 τ a z α β m).symm

end aux_sym_5167.aux_sym_6953
