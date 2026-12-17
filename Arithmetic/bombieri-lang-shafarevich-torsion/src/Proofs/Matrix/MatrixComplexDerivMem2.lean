module
public import Proofs.Matrix.MatrixComplexNorm8
public import Proofs.Matrix.MatrixComplexDerivEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem finset_prod_mem_of_matrix_lem_2 (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (k : Fin 4) (l : Fin g) :
    matrixComplexMultisetDef (S + Pi.single k {l}) τ a z =
      matrixComplexMultisetDef_5 (l ::ₘ S k) τ (a k) (z k) * ∏ i ∈ Finset.univ.erase k, matrixComplexMultisetDef_5 (S i) τ (a i) (z i) := by
  rw [matrixComplexMultisetDef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_comm, Multiset.singleton_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

theorem complex_deriv_of_matrix_lem_2 (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (a : Fin 4 → Fin g → ℝ) (z V : Fin 4 → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => matrixComplexMultisetDef S τ a (z + t • V))
      (2 * Real.pi * I * ∑ k, ∑ l, V k l * matrixComplexMultisetDef (S + Pi.single k {l}) τ a z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => matrixComplexMultisetDef_5 (S i) τ (a i) (z i + t • V i)) (x := 0)
    fun i _ => complex_deriv_of_matrix_lem_17 (S i) hτ (a i) (z i) (V i) 0
  simp only [zero_smul, add_zero] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℂ => matrixComplexMultisetDef S τ a (z + t • V)) h ?_
  simp only [finset_prod_mem_of_matrix_lem_2, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem complex_deriv_of_matrix_lem_41 (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (c : Fin 4 → ℂ) (j : Fin g) :
    HasDerivAt (fun t : ℂ => matrixComplexMultisetDef S τ a (z + t • fun k => c k • Pi.single j 1))
      (2 * Real.pi * I * ∑ k, c k * matrixComplexMultisetDef (S + Pi.single k {j}) τ a z) 0 := by
  refine (complex_deriv_of_matrix_lem_2 S hτ a z _).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by simp [Pi.single_eq_of_ne hl]]
  simp

private theorem complex_sum_lem_33 (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) (c : Fin 4 → ℂ) (j : Fin g)
    (t : ℂ) :
    complexSumDef_6 (z + t • fun k => c k • Pi.single j 1) β =
      complexSumDef_6 z β + t • fun k => (∑ m, (matrixDef_286 k m : ℂ) * c m) • Pi.single j 1 := by
  funext k l
  show ∑ m, (matrixDef_286 k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) +
      ((β l : ℕ) : ℂ) / 2 = (∑ m, (matrixDef_286 k m : ℂ) * z m l + ((β l : ℕ) : ℂ) / 2) +
      t * ((∑ m, (matrixDef_286 k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)
  have hs : ∑ m, (matrixDef_286 k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) =
      ∑ m, (matrixDef_286 k m : ℂ) * z m l +
        t * ((∑ m, (matrixDef_286 k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

private theorem aux_eq_lem_15244 (i k : Fin 4) : matrixDef_286 k i = matrixDef_286 i k := by
  fin_cases i <;> fin_cases k <;> simp [matrixDef_286]

private theorem complex_sum_eq_lem_78 (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ k, (Pi.single i 1 : Fin 4 → ℂ) k * f k = f i := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [Pi.single_eq_of_ne hk]]
  simp

private theorem complex_sum_eq_lem_53 (i k : Fin 4) :
    ∑ m, (matrixDef_286 k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m = matrixDef_286 i k := by
  simp_rw [mul_comm (matrixDef_286 k _ : ℂ)]
  rw [complex_sum_eq_lem_78, aux_eq_lem_15244]

theorem complex_sum_eq_of_matrix_lem_8 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (i : Fin 4) (j : Fin g) :
    matrixComplexMultisetDef (Pi.single i {j}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      complexExpSumDef_2 a β * ∑ k, (matrixDef_286 i k : ℂ) *
        matrixComplexMultisetDef (Pi.single k {j}) τ (sumDef_167 a α) (complexSumDef_6 z β) := by
  have hL := complex_deriv_of_matrix_lem_41 0 hτ a z (Pi.single i 1) j
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, complexExpSumDef_2 a β *
      matrixComplexMultisetDef 0 τ (sumDef_167 a α) (complexSumDef_6 (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
        Pi.single j 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, complexExpSumDef_2 a β * (2 * Real.pi * I *
        ∑ k, (∑ m, (matrixDef_286 k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m) *
          matrixComplexMultisetDef (0 + Pi.single k {j}) τ (sumDef_167 a α) (complexSumDef_6 z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    simp only [complex_sum_lem_33]
    exact complex_deriv_of_matrix_lem_41 0 hτ _ _ _ j
  have e : (fun t : ℂ => matrixComplexMultisetDef 0 τ a (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k • Pi.single j 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, complexExpSumDef_2 a β *
        matrixComplexMultisetDef 0 τ (sumDef_167 a α) (complexSumDef_6 (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
          Pi.single j 1) β) :=
    funext fun t => sum_eq_of_matrix_complex_lem_34 hτ a _
  rw [e] at hL
  have h := hL.unique hR
  simp only [complex_sum_eq_lem_78, complex_sum_eq_lem_53, zero_add] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem complex_sum_eq_of_matrix_lem_7 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (i i' : Fin 4) (j j' : Fin g) :
    matrixComplexMultisetDef (Pi.single i {j} + Pi.single i' {j'}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      complexExpSumDef_2 a β * ∑ k, ∑ k', (matrixDef_286 i k : ℂ) * (matrixDef_286 i' k' : ℂ) *
        matrixComplexMultisetDef (Pi.single k {j} + Pi.single k' {j'}) τ (sumDef_167 a α) (complexSumDef_6 z β) := by
  have hL := complex_deriv_of_matrix_lem_41 (Pi.single i {j}) hτ a z (Pi.single i' 1) j'
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, complexExpSumDef_2 a β *
      ∑ k, (matrixDef_286 i k : ℂ) * matrixComplexMultisetDef (Pi.single k {j}) τ (sumDef_167 a α)
        (complexSumDef_6 (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, complexExpSumDef_2 a β * ∑ k, (matrixDef_286 i k : ℂ) *
        (2 * Real.pi * I * ∑ k', (∑ m, (matrixDef_286 k' m : ℂ) * (Pi.single i' 1 : Fin 4 → ℂ) m) *
          matrixComplexMultisetDef (Pi.single k {j} + Pi.single k' {j'}) τ (sumDef_167 a α) (complexSumDef_6 z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    simp only [complex_sum_lem_33]
    exact complex_deriv_of_matrix_lem_41 _ hτ _ _ _ j'
  have e : (fun t : ℂ => matrixComplexMultisetDef (Pi.single i {j}) τ a
      (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, complexExpSumDef_2 a β *
        ∑ k, (matrixDef_286 i k : ℂ) * matrixComplexMultisetDef (Pi.single k {j}) τ (sumDef_167 a α)
          (complexSumDef_6 (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β) :=
    funext fun t => complex_sum_eq_of_matrix_lem_8 hτ a _ i j
  rw [e] at hL
  have h := hL.unique hR
  simp only [complex_sum_eq_lem_78, complex_sum_eq_lem_53] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end aux_sym_5167.aux_sym_6953
