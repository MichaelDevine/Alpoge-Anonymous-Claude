module

public import Proofs.MatrixLinear.CoreArithmeticNs822MatrixLinearLe

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MatrixLinearNs1754.CoreArithmeticNs822

open Matrix

theorem core_arithmetic_exists_of_closed_abs_lem {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ IsArtinGaloisEqPred1428 : Matrix (Fin g) (Fin g) ℤ, IsUnit IsArtinGaloisEqPred1428.det ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → matrixDetProdDef_6 IsArtinGaloisEqPred1428 Y ≤ matrixDetProdDef_6 U Y := by
  obtain ⟨l, hl, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := matrix_linear_le_of_matrix_lem_10 hY
  set m0 := min l 1 with hm0
  have h_lt_hyp_840 : 0 < m0 := lt_min hl one_pos
  have h_le_hyp_3246 : m0 ≤ 1 := min_le_right _ _
  have h_step_hyp_57806 : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ i, m0 ≤ congr U Y i i := by
    intro U hU i
    rw [matrix_linear_eq_of_matrix_lem_14]
    have h1 := matrix_linear_le_of_matrix_det_lem hU i
    have h2 := polynomial_rings_le_of_mvpoly_poly_lem_152 (suppSumDef U i)
    have h3 : m0 ≤ l := min_le_left _ _
    nlinarith
  set L := m0 ^ g with hL
  have h_lt_hyp_998 : 0 < L := pow_pos h_lt_hyp_840 g
  have key : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ j, congr U Y j j * L ≤ matrixDetProdDef_6 U Y := by
    intro U hU j
    rw [matrixDetProdDef_6, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_le_mul_of_nonneg_left _ (matrix_linear_lt_of_matrix_det_lem hY hU j).le
    calc L = m0 ^ g := rfl
      _ ≤ m0 ^ (Finset.univ.erase j).card := by
        apply pow_le_pow_of_le_one h_lt_hyp_840.le h_le_hyp_3246
        calc (Finset.univ.erase j).card ≤ Finset.univ.card := Finset.card_erase_le
          _ = g := by simp
      _ = ∏ _i ∈ Finset.univ.erase j, m0 := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.univ.erase j, congr U Y i i :=
        Finset.prod_le_prod₀ (fun _ _ => h_lt_hyp_840.le) (fun i _ => h_step_hyp_57806 U hU i)
  set K : ℤ := ⌈matrixDetProdDef_6 1 Y / L / l⌉ with hK
  have bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → matrixDetProdDef_6 U Y ≤ matrixDetProdDef_6 1 Y →
      ∀ k j, U k j ∈ Set.Icc (-K) K := by
    intro U hU hP k j
    have h1 : congr U Y j j ≤ matrixDetProdDef_6 1 Y / L := by
      rw [le_div_iff₀ h_lt_hyp_998]; exact (key U hU j).trans hP
    have h2 : suppSumDef U j ⬝ᵥ suppSumDef U j ≤ matrixDetProdDef_6 1 Y / L / l := by
      rw [le_div_iff₀ hl]
      have := polynomial_rings_le_of_mvpoly_poly_lem_152 (suppSumDef U j)
      rw [matrix_linear_eq_of_matrix_lem_14] at h1
      linarith
    have h3 : |(U k j : ℝ)| ≤ (K : ℝ) := by
      have a := abs_le_lem_652 (U k j)
      have b := matrix_linear_le_of_matrix_lem_84 U j k
      have c := Int.le_ceil (matrixDetProdDef_6 1 Y / L / l)
      simp only [suppSumDef] at b
      linarith
    have h4 : |U k j| ≤ K := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    exact abs_le.mp h4
  let S : Set (Matrix (Fin g) (Fin g) ℤ) := {U | IsUnit U.det ∧ matrixDetProdDef_6 U Y ≤ matrixDetProdDef_6 1 Y}
  have hfin : S.Finite := by
    have prod_prop_lem : (Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Set.Icc (-K) K).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine prod_prop_lem.subset ?_
    intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro k j
    exact bound U hU.1 hU.2 k j
  have h_mem_hyp_3632 : (1 : Matrix (Fin g) (Fin g) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨IsArtinGaloisEqPred1428, h_le_hyp_6554, artin_galois_exists_of_submodule_matrix_lem⟩ := Set.exists_min_image S (fun U => matrixDetProdDef_6 U Y) hfin ⟨1, h_mem_hyp_3632⟩
  refine ⟨IsArtinGaloisEqPred1428, h_le_hyp_6554.1, fun U hU => ?_⟩
  by_cases h : matrixDetProdDef_6 U Y ≤ matrixDetProdDef_6 1 Y
  · exact artin_galois_exists_of_submodule_matrix_lem U ⟨hU, h⟩
  · exact (artin_galois_exists_of_submodule_matrix_lem 1 h_mem_hyp_3632).trans (le_of_not_ge h)

theorem abs_le_of_matrix_det_lem_8 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → matrixDetProdDef_6 U Y ≤ matrixDetProdDef_6 V Y)
    (i j : Fin g) (hij : i ≠ j) : 2 * |congr U Y i j| ≤ congr U Y i i := by
  have step : ∀ s : ℤ, s ^ 2 = 1 → 0 ≤ 2 * (s : ℝ) * congr U Y i j + congr U Y i i := by
    intro s hs
    have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
    set V := updateCol U j (fun k => U k j + s • U k i) with h_step_hyp_56340
    have hV : IsUnit V.det := by
      rw [h_step_hyp_56340, det_updateCol_add_smul_self U hij.symm s]; exact hU
    have h_ne_hyp_402 : ∀ k, k ≠ j → suppSumDef V k = suppSumDef U k := by
      intro k hk; ext m; simp [h_step_hyp_56340, suppSumDef, updateCol_apply, hk]
    have h_step_hyp_56732 : suppSumDef V j = suppSumDef U j + (s : ℝ) • suppSumDef U i := by
      ext m; simp [h_step_hyp_56340, suppSumDef, updateCol_apply]
    have hdiag : ∀ k, k ≠ j → congr V Y k k = congr U Y k k := by
      intro k hk; rw [matrix_linear_eq_of_matrix_lem_14, matrix_linear_eq_of_matrix_lem_14, h_ne_hyp_402 k hk]
    have h_step_hyp_38906 : congr V Y j j =
        congr U Y j j + 2 * (s : ℝ) * congr U Y i j + (s : ℝ) ^ 2 * congr U Y i i := by
      rw [matrix_linear_eq_of_matrix_lem_14, matrix_linear_eq_of_matrix_lem_14, matrix_linear_eq_of_matrix_lem_14, matrix_linear_eq_of_matrix_lem_14, h_step_hyp_56732]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [matrix_linear_eq_of_matrix_lem_1018 hY.1 (suppSumDef U j) (suppSumDef U i)]
      ring
    have hP := artin_galois_exists_of_submodule_matrix_lem V hV
    rw [matrixDetProdDef_6, matrixDetProdDef_6, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hP
    have h_prod_mem_hyp_4 : ∏ k ∈ Finset.univ.erase j, congr V Y k k = ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_congr rfl fun k hk => hdiag k (Finset.ne_of_mem_erase hk)
    rw [h_prod_mem_hyp_4] at hP
    have hpos : 0 < ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_pos fun k _ => matrix_linear_lt_of_matrix_det_lem hY hU k
    have h1 := le_of_mul_le_mul_right hP hpos
    rw [h_step_hyp_38906, hs'] at h1
    linarith
  have a := step 1 (by norm_num)
  have b := step (-1) (by norm_num)
  push_cast at a b
  rcases abs_cases (congr U Y i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem combinatorics_graph_eq_of_matrix_lem_22 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) (i j : Fin g) :
    congr (U.submatrix id σ) Y i j = congr U Y (σ i) (σ j) := by
  rw [matrix_linear_eq_of_matrix_lem_14, matrix_linear_eq_of_matrix_lem_14]
  rfl

theorem det_prop_of_matrix_lem_32 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (σ : Equiv.Perm (Fin g)) : IsUnit (U.submatrix id σ).det := by
  rw [det_permute']
  exact (Units.isUnit _).map (Int.castRingHom ℤ) |>.mul hU

theorem combinatorics_graph_eq_of_matrix_lem_100 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) : matrixDetProdDef_6 (U.submatrix id σ) Y = matrixDetProdDef_6 U Y := by
  simp only [matrixDetProdDef_6, combinatorics_graph_eq_of_matrix_lem_22]
  exact Equiv.prod_comp σ (fun i => congr U Y i i)

end MatrixLinearNs1754.CoreArithmeticNs822
