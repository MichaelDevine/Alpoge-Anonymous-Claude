module
public import Proofs.Matrix.MatrixDetLinearMapEq9
public import Proofs.Matrix.MatrixComplexDeriv11
public import Proofs.Matrix.MatrixDetLinearMap12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem aux_lem_19444 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm) :
    (matrixComplexDef_99 τ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · simp [matrixComplexDef_99, hj, hτ.apply 0 j]
  · simp [matrixComplexDef_99, hi, hτ.apply 0 i]
  · simp only [matrixComplexDef_99, of_apply, hi, hj, ite_false]
    rw [hτ.apply i j, hτ.apply 0 i, hτ.apply 0 j]
    ring

private theorem ne_zero_of_matrix_complex_lem_8 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : AuxNs1421 τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos := hτ.2.diag_pos (i := 0)
  simp [h] at hpos

private theorem aux_lem_24135 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : AuxNs1421 τ) :
    AuxNs1421 (matrixComplexDef_99 τ) := by
  rw [← eq_of_matrix_complex_lem_295 (ne_zero_of_matrix_complex_lem_8 hτ)]
  exact of_matrix_complex_lem_95 aux_mem_lem_713 hτ

private theorem ne_zero_of_matrix_complex_lem_16 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : AuxNs1421 τ) :
    matrixComplexDef_68 τ ≠ 0 := by
  rw [matrixComplexDef_68, Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ne_zero_of_matrix_complex_lem_8 hτ))

private theorem eq_zero_of_matrix_complex_lem_23 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixComplexDef_99 (matrixComplexDef_99 τ) = of fun i j =>
      if i = 0 then (if j = 0 then τ 0 0 else -τ 0 j) else if j = 0 then -τ i 0 else τ i j := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp [matrixComplexDef_99]
  · simp [matrixComplexDef_99, hj]
    field_simp
  · simp [matrixComplexDef_99, hi]
    field_simp
  · simp [matrixComplexDef_99, hi, hj]
    field_simp
    ring

private theorem eq_of_matrix_complex_lem_175 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixComplexDef_99 (matrixComplexDef_99 (matrixComplexDef_99 (matrixComplexDef_99 τ))) = τ := by
  rw [eq_zero_of_matrix_complex_lem_23 h, eq_zero_of_matrix_complex_lem_23 (by simpa using h)]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

private theorem aux_eq_lem_1605 {M : ℕ} (hM : M ≠ 0) : auxDef_11426 M ^ (6 * M ^ 2) = -I := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h : ((6 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I + Real.pi / 2 * I := by
    push_cast
    field_simp
    ring
  rw [auxDef_11426, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private theorem eq_of_matrix_complex_lem_267 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixComplexDef_68 τ ^ 2 = (-I * τ 0 0)⁻¹ := by
  have h : ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 := by norm_num
  rw [matrixComplexDef_68, ← Complex.cpow_nat_mul, h, Complex.cpow_neg_one]

private theorem eq_of_matrix_complex_lem_161 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (τ 0 0)⁻¹ = -I * matrixComplexDef_68 τ ^ 2 := by
  rw [eq_of_matrix_complex_lem_267, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero), one_mul]

private theorem matrix_det_eq_of_complex_lem (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (Matrix.of fun j k => matrixComplexDef_208 τ (Pi.single j 1) k).det = (τ 0 0)⁻¹ := by
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [matrixComplexDef_208, Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
    have hji : j ≠ i := ne_of_lt hij
    simp [matrixComplexDef_208, Pi.single_apply, hji, Ne.symm hi]

theorem aux_eq_lem_14606 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : AuxStruct158 (g + 1) M, ∀ τ, Γ.act τ = matrixComplexDef_99 τ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : 2 ∣ M := (Nat.dvd_of_mod_eq_zero (by norm_num : 4 % 2 = 0)).trans h4
  obtain ⟨e, he⟩ := matrix_complex_eq_lem_50 (g := g) (M := M)
  have hsymm : ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, τ.IsSymm → (matrixComplexDef_99 τ).IsSymm :=
    fun τ hτ => aux_lem_19444 hτ
  refine ⟨{
    map := matrixComplexDef_155 matrixComplexDef_99 matrixComplexDef_68
    contDiffOn := complex_lem_205
    mapsTo := fun x hx => by
      show AuxNs1421 (matrixDef_67 (matrixComplexDef_155 matrixComplexDef_99 matrixComplexDef_68 x))
      rw [eq_of_matrix_complex_lem_218 hsymm]
      exact aux_lem_24135 hx
    surjOn := fun y hy => by
      have hy' : AuxNs1421 (matrixDef_67 y) := hy
      have hσ : AuxNs1421 (matrixComplexDef_99 (matrixComplexDef_99 (matrixComplexDef_99 (matrixDef_67 y)))) :=
        aux_lem_24135 (aux_lem_24135 (aux_lem_24135 hy'))
      obtain ⟨x, h_step_38859, hxn⟩ := eq_of_matrix_complex_lem_290 hσ
        (y none / matrixComplexDef_68 (matrixComplexDef_99 (matrixComplexDef_99 (matrixComplexDef_99 (matrixDef_67 y)))))
      refine ⟨x.1, x.2, funext fun o => ?_⟩
      cases o with
      | none =>
        rw [eq_of_matrix_complex_lem_167, h_step_38859, hxn, div_mul_cancel₀ _ (ne_zero_of_matrix_complex_lem_16 hσ)]
      | some p =>
        have hm : matrixDef_67 (matrixComplexDef_155 matrixComplexDef_99 matrixComplexDef_68 x.1) = matrixDef_67 y := by
          rw [eq_of_matrix_complex_lem_218 hsymm, h_step_38859, eq_of_matrix_complex_lem_175 (ne_zero_of_matrix_complex_lem_8 hy')]
        exact congrFun (aux_injective_lem_379 hm) p
    act := matrixComplexDef_99
    factor := matrixComplexDef_68
    fld_2967 := fun x => eq_of_matrix_complex_lem_218 hsymm _ x.1
    map_none := fun x => eq_of_matrix_complex_lem_167 _ _ x.1
    aux_sym_4023 := fun _ hτ => ne_zero_of_matrix_complex_lem_16 hτ
    perm := auxDef_1168 M
    fld_424 := auxDef_1168 2
    exponent := e
    fld_377 := 6 * M ^ 2 * (g + 2)
    fld_849 := 6 * M ^ 2
    fld_809 := fun _ _ h => aux_lem_27448 h4 h
    fld_1841 := fun _ _ h => aux_lem_1100 h2 h
    aux_sym_3965 := fun τ hτ a => by
      rw [matrixComplexDef_138, matrixComplexDef_138, eq_of_matrix_complex_lem_196, eq_of_matrix_complex_lem_196]
      exact (he τ hτ a).1
    aux_sym_10466 := fun τ hτ E => ?_
    det_linear_map_fld := fun x => by
      rw [det_linear_map_lem_2, pow_mul, aux_eq_lem_1605 hM.ne'] }, fun _ => rfl⟩
  set G : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.of fun i k => matrixComplexMultisetDef_6 {k} M (matrixComplexDef_99 τ) 0 (auxDef_1168 M (E i))
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun j k => matrixComplexDef_208 τ (Pi.single j 1) k
  have hrows : (Matrix.of fun i j => matrixComplexMultisetDef_6 {j} M τ 0 (E i)) =
      Matrix.of fun i j => (auxDef_11426 M ^ e (E i) * matrixComplexDef_68 τ) * (G * Lᵀ) i j := by
    ext i j
    rw [of_apply, (he τ hτ (E i)).2 j, of_apply, Matrix.mul_apply]
    simp only [G, L, of_apply, transpose_apply, mul_comm]
  have aux_sym_8200 : ∏ i, (auxDef_11426 M ^ e (E i) * matrixComplexDef_68 τ) =
      auxDef_11426 M ^ (∑ i, e (E i)) * matrixComplexDef_68 τ ^ (g + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hG : G.det = matrixDetComplexDef_47 M (matrixComplexDef_99 τ) (auxDef_1168 M ∘ E) := rfl
  rw [matrixDetComplexDef_47, hrows, det_mul_column, aux_sym_8200, det_mul, det_transpose, ← hG,
    matrix_det_eq_of_complex_lem, eq_of_matrix_complex_lem_161, ← aux_eq_lem_1605 hM.ne']
  ring

end aux_sym_5167.aux_sym_6953
