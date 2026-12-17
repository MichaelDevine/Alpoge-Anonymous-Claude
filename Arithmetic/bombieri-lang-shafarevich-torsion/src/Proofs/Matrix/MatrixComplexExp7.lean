module
public import Proofs.Matrix.MatrixComplexExp6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma complex_exp_lem_5 (n m : Fin g → ℤ) (a : Fin g → ℝ) :
    exp (2 * Real.pi * I * ((fun j => (((n j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ fun j => (m j : ℂ))) =
      exp (2 * Real.pi * I * ∑ j, (a j : ℂ) * m j) := by
  have h : 2 * (Real.pi : ℂ) * I * ((fun j => (((n j : ℝ) + a j : ℝ) : ℂ)) ⬝ᵥ fun j => (m j : ℂ)) =
      2 * Real.pi * I * ∑ j, (a j : ℂ) * m j + ((∑ j, n j * m j : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [dotProduct]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma complex_exp_of_matrix_lem_35 (τ : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ) (u : Fin g → ℝ) :
    aux_sym_8395 τ (fun j => z j + w j) u =
      exp (2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ w)) * aux_sym_8395 τ z u := by
  unfold aux_sym_8395
  rw [← Complex.exp_add]
  congr 1
  have h : (fun j => z j + w j) = z + w := rfl
  rw [h, dotProduct_add]
  ring

private lemma eq_of_matrix_complex_lem_108 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) :
    aux_sym_8395 τ (-z) (-u) = aux_sym_8395 τ z u := by
  unfold aux_sym_8395
  have h : (fun j => (((-u) j : ℝ) : ℂ)) = -fun j => (u j : ℂ) := by
    funext j
    simp
  rw [h]
  simp [Matrix.mulVec_neg]

private lemma card_eq_of_multiset_lem (s : Multiset (Fin g)) (u : Fin g → ℝ) :
    auxDef_3497 s (-u) = (-1) ^ s.card * auxDef_3497 s u := by
  unfold auxDef_3497
  simp only [Pi.neg_apply, Complex.ofReal_neg]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
    ring

private def aux_sym_269 {M : ℕ} (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < M)
    generalize x % (M : ℤ) = r at h1 h2 ⊢
    omega⟩

private lemma aux_eq_lem_13961 {M : ℕ} (hM : 0 < M) (x : ℤ) : ((aux_sym_269 hM x : ℕ) : ℤ) = x % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

theorem eq_of_matrix_complex_lem_168 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ)
    (m : Fin g → ℤ) (z : Fin g → ℂ) : matrixComplexMultisetDef_5 s τ (fun j => a j + m j) z = matrixComplexMultisetDef_5 s τ a z := by
  unfold matrixComplexMultisetDef_5
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun n => ?_
  congr 2 <;> funext j <;> simp <;> ring

theorem complex_exp_of_matrix_lem_16 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ)
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    matrixComplexMultisetDef_5 s τ a (fun j => z j + m j) =
      exp (2 * Real.pi * I * ∑ j, (a j : ℂ) * m j) * matrixComplexMultisetDef_5 s τ a z := by
  unfold matrixComplexMultisetDef_5
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [complex_exp_of_matrix_lem_35 τ z (fun j => (m j : ℂ)), complex_exp_lem_5]
  ring

theorem card_eq_of_matrix_complex_lem_2 (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : matrixComplexMultisetDef_5 s τ (-a) (-z) = (-1) ^ s.card * matrixComplexMultisetDef_5 s τ a z := by
  unfold matrixComplexMultisetDef_5
  rw [← tsum_mul_left]
  conv_lhs => rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, ← card_eq_of_multiset_lem, ← eq_of_matrix_complex_lem_108 τ z]
  congr 2 <;> funext j <;> simp <;> ring

theorem matrix_complex_exists_lem_7 {M : ℕ} (hM : 0 < M) (a b : Fin g → ℤ) :
    ∃ (c : aux_sym_10374 g M) (k : ℕ), (∀ j, ((c.1 j : ℕ) : ℤ) ≡ a j [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ b j [ZMOD M]) ∧
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
        matrixComplexMultisetDef_5 s τ (fun j => (a j : ℝ) / M) (fun j => z j + (b j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ k * matrixComplexMultisetDef_6 s M τ z c := by
  set N : ℤ := ∑ j, a j % M * (b j / M) with hN
  refine ⟨(fun j => aux_sym_269 hM (a j), fun j => aux_sym_269 hM (b j)), (N % M).toNat,
    fun j => ⟨?_, ?_⟩, fun s τ z => ?_⟩
  · rw [aux_eq_lem_13961]
    exact Int.mod_modEq _ _
  · rw [aux_eq_lem_13961]
    exact Int.mod_modEq _ _
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hres : ∀ x : ℤ, ((aux_sym_269 hM x : ℕ) : ℂ) = ((x % M : ℤ) : ℂ) := fun x => by
    rw [← aux_eq_lem_13961 hM x]
    simp
  have hA : (fun j => (a j : ℝ) / M) = fun j => ((aux_sym_269 hM (a j) : ℕ) : ℝ) / M + ((a j / M : ℤ) : ℝ) := by
    funext j
    have h1 : ((aux_sym_269 hM (a j) : ℕ) : ℝ) = ((a j % M : ℤ) : ℝ) := by
      rw [← aux_eq_lem_13961 hM (a j)]
      simp
    have h2 : ((a j : ℤ) : ℝ) = ((a j % M : ℤ) : ℝ) + M * ((a j / M : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (a j) M).symm
    rw [h1]
    conv_lhs => rw [h2]
    field_simp
  have hB : (fun j => z j + (b j : ℂ) / M) =
      fun j => (z j + ((aux_sym_269 hM (b j) : ℕ) : ℂ) / M) + ((b j / M : ℤ) : ℂ) := by
    funext j
    have h2 : ((b j : ℤ) : ℂ) = ((b j % M : ℤ) : ℂ) + M * ((b j / M : ℤ) : ℂ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (b j) M).symm
    rw [hres, h2]
    field_simp
    ring
  have hk : (((N % M).toNat : ℕ) : ℤ) = N % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have h_step_16341 : ((N : ℤ) : ℂ) = (((N % M).toNat : ℕ) : ℂ) + M * ((N / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv N M
    rw [← hk] at h
    exact_mod_cast h.symm
  have hS : ∑ j, ((((aux_sym_269 hM (a j) : ℕ) : ℝ) / M : ℝ) : ℂ) * ((b j / M : ℤ) : ℂ) = (N : ℂ) / M := by
    rw [hN]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hres]
    field_simp
  have aux_sym_4200 : exp (2 * Real.pi * I * ∑ j, ((((aux_sym_269 hM (a j) : ℕ) : ℝ) / M : ℝ) : ℂ) * ((b j / M : ℤ) : ℂ)) =
      exp (2 * Real.pi * I / M) ^ (N % M).toNat := by
    have h : 2 * (Real.pi : ℂ) * I * ∑ j, ((((aux_sym_269 hM (a j) : ℕ) : ℝ) / M : ℝ) : ℂ) * ((b j / M : ℤ) : ℂ) =
        ((N % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((N / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [hS, h_step_16341]
      field_simp
    rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  calc matrixComplexMultisetDef_5 s τ (fun j => (a j : ℝ) / M) (fun j => z j + (b j : ℂ) / M)
      = matrixComplexMultisetDef_5 s τ (fun j => ((aux_sym_269 hM (a j) : ℕ) : ℝ) / M)
          (fun j => (z j + ((aux_sym_269 hM (b j) : ℕ) : ℂ) / M) + ((b j / M : ℤ) : ℂ)) := by
        rw [hA, hB]
        exact eq_of_matrix_complex_lem_168 _ _ _ (fun j => a j / M) _
    _ = _ := complex_exp_of_matrix_lem_16 _ _ _ _ _
    _ = _ := by
        rw [aux_sym_4200]
        rfl

end aux_sym_5167.aux_sym_6953
