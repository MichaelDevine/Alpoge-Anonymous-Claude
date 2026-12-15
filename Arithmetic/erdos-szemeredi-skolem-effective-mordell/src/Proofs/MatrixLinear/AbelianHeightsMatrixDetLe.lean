module
public import Proofs.MatrixLinear.CoreArithmeticNs3868MatrixDetProd

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix CoreArithmeticNs3868

private theorem matrix_det_le_lem_6 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ k, δ ≤ matrixMatrixDef_266 Y U k k := by
  obtain ⟨ε, hε, hle⟩ := matrix_linear_ne_zero_of_matrix_lem_16 hY
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun U hU k ↦ ?_⟩
  have hcol : (fun i ↦ U i k) ≠ 0 := by
    intro h
    exact hU.ne_zero (det_eq_zero_of_column_eq_zero k fun i ↦ congrFun h i)
  rw [matrix_linear_eq_of_matrix_lem_74]
  exact (min_le_left _ _).trans (hle _ hcol)

private theorem matrix_det_abs_le_lem_4 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    (P : ℝ) :
    {U : Matrix (Fin g) (Fin g) ℤ | IsUnit U.det ∧ ∏ i, matrixMatrixDef_266 Y U i i ≤ P}.Finite := by
  obtain ⟨δ, hδ, hδ1, hle⟩ := matrix_det_le_lem_6 hY
  obtain ⟨K, hK⟩ := abs_le_of_matrix_lem_38 hY (P / δ ^ g)
  refine (Set.finite_Icc (-(fun _ _ ↦ K) : Fin g → Fin g → ℤ) (fun _ _ ↦ K)).subset ?_
  rintro (U : Matrix (Fin g) (Fin g) ℤ) ⟨hU, hP⟩
  have hentry : ∀ k, matrixMatrixDef_266 Y U k k ≤ P / δ ^ g := by
    intro k
    rw [le_div_iff₀ (pow_pos hδ g)]
    have h1 : δ ^ g ≤ ∏ i ∈ Finset.univ.erase k, matrixMatrixDef_266 Y U i i := by
      calc δ ^ g ≤ δ ^ (Finset.univ.erase k).card :=
            pow_le_pow_of_le_one hδ.le hδ1 (Finset.card_erase_le.trans (by simp))
        _ = ∏ i ∈ Finset.univ.erase k, δ := (Finset.prod_const δ).symm
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) (fun i _ ↦ hle U hU i)
    calc matrixMatrixDef_266 Y U k k * δ ^ g
        ≤ matrixMatrixDef_266 Y U k k * ∏ i ∈ Finset.univ.erase k, matrixMatrixDef_266 Y U i i :=
          mul_le_mul_of_nonneg_left h1 (hδ.le.trans (hle U hU k))
      _ = ∏ i, matrixMatrixDef_266 Y U i i :=
          Finset.mul_prod_erase Finset.univ (fun i ↦ matrixMatrixDef_266 Y U i i) (Finset.mem_univ k)
      _ ≤ P := hP
  have hb : ∀ i k, |U i k| ≤ K := fun i k ↦
    hK (fun i ↦ U i k) (by have := hentry k; rwa [matrix_linear_eq_of_matrix_lem_74] at this) i
  refine Set.mem_Icc.2 ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
  · simpa using (abs_le.1 (hb i k)).1
  · exact (abs_le.1 (hb i k)).2

private theorem matrix_linear_eq_of_matrix_lem_662 {g : ℕ} {G : Matrix (Fin g) (Fin g) ℝ}
    (hG : Gᵀ = G) {i j : Fin g} (hij : i ≠ j) (c : ℤ) (k : Fin g) :
    matrixMatrixDef_266 G (transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
  have hji : G j i = G i j := by simpa using congrFun (congrFun hG i) j
  rw [matrix_linear_eq_of_matrix_lem_74]
  split_ifs with hk
  · subst hk
    have hcol : (fun l ↦ ((transvection i k c l k : ℤ) : ℝ)) =
        Pi.single k 1 + (c : ℝ) • Pi.single i 1 := by
      funext l
      by_cases hl : l = k
      · subst hl
        simp [transvection, hij]
      · by_cases hli : l = i
        · subst hli
          simp [transvection, hl]
        · simp [transvection, one_apply, hl, hli, Ne.symm hli]
    rw [hcol]
    simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, dotProduct_smul,
      smul_dotProduct, mulVec_single_one, single_dotProduct, col_apply, smul_eq_mul, one_mul]
    rw [hji]
    ring
  · have hcol : (fun l ↦ ((transvection i j c l k : ℤ) : ℝ)) = Pi.single k 1 := by
      funext l
      simp [transvection, one_apply, Pi.single_apply, Ne.symm hk]
    rw [hcol]
    simp

private theorem matrix_det_abs_ne_lem {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) {U₀ : Matrix (Fin g) (Fin g) ℤ} (hU₀ : IsUnit U₀.det) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∏ i, matrixMatrixDef_266 Y U i i ≤ ∏ i, matrixMatrixDef_266 Y U₀ i i ∧
        ∀ i j, i ≠ j → 2 * |matrixMatrixDef_266 Y U i j| ≤ matrixMatrixDef_266 Y U i i := by
  have hfin := matrix_det_abs_le_lem_4 hY (∏ i, matrixMatrixDef_266 Y U₀ i i)
  obtain ⟨U, h_mem_hyp_2680, artin_galois_exists_of_submodule_matrix_lem⟩ := hfin.toFinset.exists_min_image (fun U ↦ ∏ i, matrixMatrixDef_266 Y U i i)
    ⟨U₀, hfin.mem_toFinset.2 ⟨hU₀, le_rfl⟩⟩
  obtain ⟨hU, h_le_hyp_9500⟩ := hfin.mem_toFinset.1 h_mem_hyp_2680
  refine ⟨U, hU, h_le_hyp_9500, fun i j hij ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h_step_hyp_23406 : (matrixMatrixDef_266 Y U).PosDef := matrix_linear_prop_of_matrix_det_lem_4 hY hU
  have h_le_hyp_6126 : (matrixMatrixDef_266 Y U)ᵀ = matrixMatrixDef_266 Y U := by
    have := h_step_hyp_23406.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set G := matrixMatrixDef_266 Y U with h_step_hyp_17858
  set c : ℤ := if 0 ≤ G i j then -1 else 1 with hc
  have polyCoeffSumDef_2 : 2 * (c : ℝ) * G i j = -(2 * |G i j|) := by
    rw [hc]
    split_ifs with h
    · rw [abs_of_nonneg h]; push_cast; ring
    · rw [abs_of_neg (not_le.1 h)]; push_cast; ring
  have norm_le_lem_26 : (c : ℝ) ^ 2 = 1 := by
    rw [hc]; split_ifs <;> norm_num
  have hU' : IsUnit (U * transvection i j c).det := by
    rw [det_mul, det_transvection_of_ne _ _ hij, mul_one]
    exact hU
  have hdiag : ∀ k, matrixMatrixDef_266 Y (U * transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
    intro k
    rw [matrix_linear_eq_of_matrix_lem_102]
    exact matrix_linear_eq_of_matrix_lem_662 h_le_hyp_6126 hij c k
  have h_lt_hyp_788 : matrixMatrixDef_266 Y (U * transvection i j c) j j < G j j := by
    simp only [hdiag, ↓reduceIte, polyCoeffSumDef_2, norm_le_lem_26]
    linarith
  have h_prod_mem_hyp_4 : ∏ k ∈ Finset.univ.erase j, matrixMatrixDef_266 Y (U * transvection i j c) k k =
      ∏ k ∈ Finset.univ.erase j, G k k :=
    Finset.prod_congr rfl fun k hk ↦ by simp [hdiag, Finset.ne_of_mem_erase hk]
  have hpos : 0 < ∏ k ∈ Finset.univ.erase j, G k k := Finset.prod_pos fun k _ ↦ h_step_hyp_23406.diag_pos
  have hlt' : ∏ k, matrixMatrixDef_266 Y (U * transvection i j c) k k < ∏ k, G k k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun k ↦ G k k) (Finset.mem_univ j), h_prod_mem_hyp_4]
    exact mul_lt_mul_of_pos_right h_lt_hyp_788 hpos
  have hmem : U * transvection i j c ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨hU', hlt'.le.trans h_le_hyp_9500⟩
  exact absurd (artin_galois_exists_of_submodule_matrix_lem _ hmem) (not_le.2 hlt')


theorem matrix_linear_eq_lem_1346 : IsMatrixLinearEqPred776 := by
  intro C hC g
  obtain ⟨h_lt_hyp_366, hA⟩ := hC g
  refine ⟨by unfold matrixLinearDef_1024; positivity, fun Y hY ↦ ?_⟩
  obtain ⟨U₀, hU₀, h_step_hyp_20360⟩ := hA Y hY
  obtain ⟨U₁, hU₁, h_step_hyp_37718, h_step_hyp_26672⟩ := matrix_det_abs_ne_lem hY hU₀
  set σ := Tuple.sort (fun i ↦ matrixMatrixDef_266 Y U₁ i i)
  have hU : IsUnit (U₁.submatrix id σ).det := by
    rw [det_permute']
    exact IsUnit.mul (by simp) hU₁
  refine ⟨U₁.submatrix id σ, hU, ?_⟩
  have hY' : matrixMatrixDef_266 Y (U₁.submatrix id σ) = (matrixMatrixDef_266 Y U₁).submatrix σ σ :=
    matrix_linear_eq_of_matrix_lem_132 Y U₁ σ
  change (∀ i j, i ≤ j →
      matrixMatrixDef_266 Y (U₁.submatrix id σ) i i ≤ matrixMatrixDef_266 Y (U₁.submatrix id σ) j j) ∧
    (∀ i j, i < j →
      2 * |matrixMatrixDef_266 Y (U₁.submatrix id σ) i j| ≤ matrixMatrixDef_266 Y (U₁.submatrix id σ) i i) ∧
    ∀ m : Fin g → ℝ, 1 / (C g * (g.factorial * g + 1)) *
      ∑ i, matrixMatrixDef_266 Y (U₁.submatrix id σ) i i * m i ^ 2 ≤
        m ⬝ᵥ matrixMatrixDef_266 Y (U₁.submatrix id σ) *ᵥ m
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun m ↦ ?_⟩
  · rw [hY']
    exact Tuple.monotone_sort (fun i ↦ matrixMatrixDef_266 Y U₁ i i) hij
  · rw [hY']
    exact h_step_hyp_26672 (σ i) (σ j) (σ.injective.ne hij.ne)
  · have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, matrixMatrixDef_266 Y (U₁.submatrix id σ) i i ≤
        C g * (matrixMatrixDef_266 Y (U₁.submatrix id σ)).det := by
      rw [det_eq_of_matrix_lem_78 Y hU, hY']
      calc ∏ i, (matrixMatrixDef_266 Y U₁).submatrix σ σ i i = ∏ i, matrixMatrixDef_266 Y U₁ i i :=
            Equiv.prod_comp σ (fun i ↦ matrixMatrixDef_266 Y U₁ i i)
        _ ≤ _ := h_step_hyp_37718.trans h_step_hyp_20360
    have h := sum_le_of_matrix_det_lem (matrix_linear_prop_of_matrix_det_lem_4 hY hU) h_lt_hyp_366 mvpoly_poly_tot_deg_le_lem_206 m
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h
      _ = _ := by ring

end Arithmetic2.AbelianHeights
