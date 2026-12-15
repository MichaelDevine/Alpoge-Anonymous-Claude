module
public import Proofs.ComplexAnalytic.AbelianHeightsDetProdEq
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph92
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem matrix_linear_eq_zero_lem_988 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm) :
    (matrixDetAbsDef τ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · simp [matrixDetAbsDef, hj, hτ.apply 0 j]
  · simp [matrixDetAbsDef, hi, hτ.apply 0 i]
  · simp only [matrixDetAbsDef, of_apply, hi, hj, ite_false]
    rw [hτ.apply i j, hτ.apply 0 i, hτ.apply 0 j]
    ring

private theorem combinatorics_graph_ne_zero_of_matrix_lem_4 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos := hτ.2.diag_pos (i := 0)
  simp [h] at hpos

private theorem combinatorics_graph_prop_of_matrix_lem_26 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) :
    Siegel (matrixDetAbsDef τ) := by
  rw [← core_arithmetic_eq_of_matrix_lem_882 (combinatorics_graph_ne_zero_of_matrix_lem_4 hτ)]
  exact matrix_linear_prop_of_matrix_lem_216 matrix_det_mem_lem_12 hτ

private theorem combinatorics_graph_ne_zero_of_matrix_lem_6 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) :
    matrixDef_376 τ ≠ 0 := by
  rw [matrixDef_376, Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (combinatorics_graph_ne_zero_of_matrix_lem_4 hτ))

private theorem combinatorics_graph_eq_zero_of_matrix_lem_6 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixDetAbsDef (matrixDetAbsDef τ) = of fun i j =>
      if i = 0 then (if j = 0 then τ 0 0 else -τ 0 j) else if j = 0 then -τ i 0 else τ i j := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp [matrixDetAbsDef]
  · simp [matrixDetAbsDef, hj]
    field_simp
  · simp [matrixDetAbsDef, hi]
    field_simp
  · simp [matrixDetAbsDef, hi, hj]
    field_simp
    ring

private theorem combinatorics_graph_eq_of_matrix_lem_82 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixDetAbsDef (matrixDetAbsDef (matrixDetAbsDef (matrixDetAbsDef τ))) = τ := by
  rw [combinatorics_graph_eq_zero_of_matrix_lem_6 h, combinatorics_graph_eq_zero_of_matrix_lem_6 (by simpa using h)]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

private theorem combinatorics_graph_ne_zero_lem_58 {M : ℕ} (hM : M ≠ 0) : matrixLinearDef_1310 M ^ (6 * M ^ 2) = -I := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h : ((6 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I + Real.pi / 2 * I := by
    push_cast
    field_simp
    ring
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private theorem combinatorics_graph_eq_of_matrix_lem_132 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixDef_376 τ ^ 2 = (-I * τ 0 0)⁻¹ := by
  have h : ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 := by norm_num
  rw [matrixDef_376, ← Complex.cpow_nat_mul, h, Complex.cpow_neg_one]

private theorem combinatorics_graph_eq_of_matrix_lem_66 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (τ 0 0)⁻¹ = -I * matrixDef_376 τ ^ 2 := by
  rw [combinatorics_graph_eq_of_matrix_lem_132, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero), one_mul]

private theorem matrix_det_eq_lem_4 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (Matrix.of fun j k => matrixMatrixDef_308 τ (Pi.single j 1) k).det = (τ 0 0)⁻¹ := by
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [matrixMatrixDef_308, Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
    have hji : j ≠ i := ne_of_lt hij
    simp [matrixMatrixDef_308, Pi.single_apply, hji, Ne.symm hi]

theorem combinatorics_graph_eq_lem_5574 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : MatrixLinearNs1210 (g + 1) M, ∀ τ, Γ.act τ = matrixDetAbsDef τ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : 2 ∣ M := (Nat.dvd_of_mod_eq_zero (by norm_num : 4 % 2 = 0)).trans h4
  obtain ⟨e, he⟩ := matrix_sum_eq_lem_174 (g := g) (M := M)
  have hsymm : ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, τ.IsSymm → (matrixDetAbsDef τ).IsSymm :=
    fun τ hτ => matrix_linear_eq_zero_lem_988 hτ
  refine ⟨{
    map := matrixDef_718 matrixDetAbsDef matrixDef_376
    contDiffOn := complex_analytic_prop_lem_74
    mapsTo := fun x hx => by
      show Siegel (matrixDef_182 (matrixDef_718 matrixDetAbsDef matrixDef_376 x))
      rw [core_arithmetic_eq_of_matrix_lem_644 hsymm]
      exact combinatorics_graph_prop_of_matrix_lem_26 hx
    surjOn := fun y hy => by
      have hy' : Siegel (matrixDef_182 y) := hy
      have hσ : Siegel (matrixDetAbsDef (matrixDetAbsDef (matrixDetAbsDef (matrixDef_182 y)))) :=
        combinatorics_graph_prop_of_matrix_lem_26 (combinatorics_graph_prop_of_matrix_lem_26 (combinatorics_graph_prop_of_matrix_lem_26 hy'))
      obtain ⟨x, h_step_hyp_43982, hxn⟩ := combinatorics_graph_eq_of_matrix_lem_146 hσ
        (y none / matrixDef_376 (matrixDetAbsDef (matrixDetAbsDef (matrixDetAbsDef (matrixDef_182 y)))))
      refine ⟨x.1, x.2, funext fun o => ?_⟩
      cases o with
      | none =>
        rw [core_arithmetic_eq_of_matrix_lem_500, h_step_hyp_43982, hxn, div_mul_cancel₀ _ (combinatorics_graph_ne_zero_of_matrix_lem_6 hσ)]
      | some p =>
        have hm : matrixDef_182 (matrixDef_718 matrixDetAbsDef matrixDef_376 x.1) = matrixDef_182 y := by
          rw [core_arithmetic_eq_of_matrix_lem_644 hsymm, h_step_hyp_43982, combinatorics_graph_eq_of_matrix_lem_82 (combinatorics_graph_ne_zero_of_matrix_lem_4 hy')]
        exact congrFun (inj_eq_lem_530 hm) p
    act := matrixDetAbsDef
    factor := matrixDef_376
    prop_fld_2376 := fun x => core_arithmetic_eq_of_matrix_lem_644 hsymm _ x.1
    map_none := fun x => core_arithmetic_eq_of_matrix_lem_500 _ _ x.1
    polynomial_rings_ne_zero_lem_186 := fun _ hτ => combinatorics_graph_ne_zero_of_matrix_lem_6 hτ
    perm := combinatoricsGraphDef_92 M
    val_fld_912 := combinatoricsGraphDef_92 2
    exponent := e
    val_fld_808 := 6 * M ^ 2 * (g + 2)
    val_fld_1910 := 6 * M ^ 2
    prop_fld_594 := fun _ _ h => combinatorics_graph_prop_lem_1358 h4 h
    prop_fld_1462 := fun _ _ h => combinatorics_graph_prop_lem_20 h2 h
    sum_eq_of_matrix_lem_112 := fun τ hτ a => by
      rw [matrixDef_668, matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, combinatorics_graph_eq_of_matrix_lem_98]
      exact (he τ hτ a).1
    matrix_det_eq_lem_366 := fun τ hτ E => ?_
    det_deriv_eq_fld := fun x => by
      rw [det_deriv_prop_lem, pow_mul, combinatorics_graph_ne_zero_lem_58 hM.ne'] }, fun _ => rfl⟩
  set G : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.of fun i k => matrixDef_900 {k} M (matrixDetAbsDef τ) 0 (combinatoricsGraphDef_92 M (E i))
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun j k => matrixMatrixDef_308 τ (Pi.single j 1) k
  have hrows : (Matrix.of fun i j => matrixDef_900 {j} M τ 0 (E i)) =
      Matrix.of fun i j => (matrixLinearDef_1310 M ^ e (E i) * matrixDef_376 τ) * (G * Lᵀ) i j := by
    ext i j
    rw [of_apply, (he τ hτ (E i)).2 j, of_apply, Matrix.mul_apply]
    simp only [G, L, of_apply, transpose_apply, mul_comm]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (matrixLinearDef_1310 M ^ e (E i) * matrixDef_376 τ) =
      matrixLinearDef_1310 M ^ (∑ i, e (E i)) * matrixDef_376 τ ^ (g + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hG : G.det = matrixDetMatrixDef_14 M (matrixDetAbsDef τ) (combinatoricsGraphDef_92 M ∘ E) := rfl
  rw [matrixDetMatrixDef_14, hrows, det_mul_column, mvpoly_poly_tot_deg_le_lem_206, det_mul, det_transpose, ← hG,
    matrix_det_eq_lem_4, combinatorics_graph_eq_of_matrix_lem_66, ← combinatorics_graph_ne_zero_lem_58 hM.ne']
  ring

end Arithmetic2.AbelianHeights
