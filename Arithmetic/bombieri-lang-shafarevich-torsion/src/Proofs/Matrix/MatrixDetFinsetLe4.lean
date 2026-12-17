module

public import Proofs.Matrix.MatrixDetFinsetLe

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace AuxNs4386.AuxNs1531

open Matrix

theorem aux_lem_249 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ aux_sym_7338 : Matrix (Fin g) (Fin g) ℤ, IsUnit aux_sym_7338.det ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → matrixProdDef_5 aux_sym_7338 Y ≤ matrixProdDef_5 U Y := by
  obtain ⟨l, hl, aux_sym_8976⟩ := le_of_matrix_lem_49 hY
  set m0 := min l 1 with hm0
  have h_step_20982 : 0 < m0 := lt_min hl one_pos
  have h_step_11877 : m0 ≤ 1 := min_le_right _ _
  have h_step_51162 : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ i, m0 ≤ congr U Y i i := by
    intro U hU i
    rw [aux_sym_355]
    have h1 := le_of_matrix_det_lem_2 hU i
    have h2 := aux_sym_8976 (aux_sym_139 U i)
    have h3 : m0 ≤ l := min_le_left _ _
    nlinarith
  set L := m0 ^ g with hL
  have h_step_25146 : 0 < L := pow_pos h_step_20982 g
  have key : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ j, congr U Y j j * L ≤ matrixProdDef_5 U Y := by
    intro U hU j
    rw [matrixProdDef_5, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_le_mul_of_nonneg_left _ (lt_of_matrix_det_lem hY hU j).le
    calc L = m0 ^ g := rfl
      _ ≤ m0 ^ (Finset.univ.erase j).card := by
        apply pow_le_pow_of_le_one h_step_20982.le h_step_11877
        calc (Finset.univ.erase j).card ≤ Finset.univ.card := Finset.card_erase_le
          _ = g := by simp
      _ = ∏ _i ∈ Finset.univ.erase j, m0 := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.univ.erase j, congr U Y i i :=
        Finset.prod_le_prod₀ (fun _ _ => h_step_20982.le) (fun i _ => h_step_51162 U hU i)
  set K : ℤ := ⌈matrixProdDef_5 1 Y / L / l⌉ with hK
  have bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → matrixProdDef_5 U Y ≤ matrixProdDef_5 1 Y →
      ∀ k j, U k j ∈ Set.Icc (-K) K := by
    intro U hU hP k j
    have h1 : congr U Y j j ≤ matrixProdDef_5 1 Y / L := by
      rw [le_div_iff₀ h_step_25146]; exact (key U hU j).trans hP
    have h2 : aux_sym_139 U j ⬝ᵥ aux_sym_139 U j ≤ matrixProdDef_5 1 Y / L / l := by
      rw [le_div_iff₀ hl]
      have := aux_sym_8976 (aux_sym_139 U j)
      rw [aux_sym_355] at h1
      linarith
    have h3 : |(U k j : ℝ)| ≤ (K : ℝ) := by
      have a := aux_le_lem_2940 (U k j)
      have b := le_of_matrix_lem_176 U j k
      have c := Int.le_ceil (matrixProdDef_5 1 Y / L / l)
      simp only [aux_sym_139] at b
      linarith
    have h4 : |U k j| ≤ K := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    exact abs_le.mp h4
  let S : Set (Matrix (Fin g) (Fin g) ℤ) := {U | IsUnit U.det ∧ matrixProdDef_5 U Y ≤ matrixProdDef_5 1 Y}
  have hfin : S.Finite := by
    have aux_sym_903 : (Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Set.Icc (-K) K).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine aux_sym_903.subset ?_
    intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro k j
    exact bound U hU.1 hU.2 k j
  have h_step_46688 : (1 : Matrix (Fin g) (Fin g) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨aux_sym_7338, h_step_23455, aux_sym_2099⟩ := Set.exists_min_image S (fun U => matrixProdDef_5 U Y) hfin ⟨1, h_step_46688⟩
  refine ⟨aux_sym_7338, h_step_23455.1, fun U hU => ?_⟩
  by_cases h : matrixProdDef_5 U Y ≤ matrixProdDef_5 1 Y
  · exact aux_sym_2099 U ⟨hU, h⟩
  · exact (aux_sym_2099 1 h_step_46688).trans (le_of_not_ge h)

theorem le_of_matrix_det_lem_32 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (aux_sym_2099 : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → matrixProdDef_5 U Y ≤ matrixProdDef_5 V Y)
    (i j : Fin g) (hij : i ≠ j) : 2 * |congr U Y i j| ≤ congr U Y i i := by
  have step : ∀ s : ℤ, s ^ 2 = 1 → 0 ≤ 2 * (s : ℝ) * congr U Y i j + congr U Y i i := by
    intro s hs
    have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
    set V := updateCol U j (fun k => U k j + s • U k i) with h_step_49860
    have hV : IsUnit V.det := by
      rw [h_step_49860, det_updateCol_add_smul_self U hij.symm s]; exact hU
    have h_step_49790 : ∀ k, k ≠ j → aux_sym_139 V k = aux_sym_139 U k := by
      intro k hk; ext m; simp [h_step_49860, aux_sym_139, updateCol_apply, hk]
    have h_step_50230 : aux_sym_139 V j = aux_sym_139 U j + (s : ℝ) • aux_sym_139 U i := by
      ext m; simp [h_step_49860, aux_sym_139, updateCol_apply]
    have hdiag : ∀ k, k ≠ j → congr V Y k k = congr U Y k k := by
      intro k hk; rw [aux_sym_355, aux_sym_355, h_step_49790 k hk]
    have h_step_34372 : congr V Y j j =
        congr U Y j j + 2 * (s : ℝ) * congr U Y i j + (s : ℝ) ^ 2 * congr U Y i i := by
      rw [aux_sym_355, aux_sym_355, aux_sym_355, aux_sym_355, h_step_50230]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [aux_sym_7949 hY.1 (aux_sym_139 U j) (aux_sym_139 U i)]
      ring
    have hP := aux_sym_2099 V hV
    rw [matrixProdDef_5, matrixProdDef_5, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hP
    have h_step_12352 : ∏ k ∈ Finset.univ.erase j, congr V Y k k = ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_congr rfl fun k hk => hdiag k (Finset.ne_of_mem_erase hk)
    rw [h_step_12352] at hP
    have hpos : 0 < ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_pos fun k _ => lt_of_matrix_det_lem hY hU k
    have h1 := le_of_mul_le_mul_right hP hpos
    rw [h_step_34372, hs'] at h1
    linarith
  have a := step 1 (by norm_num)
  have b := step (-1) (by norm_num)
  push_cast at a b
  rcases abs_cases (congr U Y i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem eq_of_matrix_lem_186 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) (i j : Fin g) :
    congr (U.submatrix id σ) Y i j = congr U Y (σ i) (σ j) := by
  rw [aux_sym_355, aux_sym_355]
  rfl

theorem det_of_matrix_lem_13 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (σ : Equiv.Perm (Fin g)) : IsUnit (U.submatrix id σ).det := by
  rw [det_permute']
  exact (Units.isUnit _).map (Int.castRingHom ℤ) |>.mul hU

theorem aux_sym_7341 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) : matrixProdDef_5 (U.submatrix id σ) Y = matrixProdDef_5 U Y := by
  simp only [matrixProdDef_5, eq_of_matrix_lem_186]
  exact Equiv.prod_comp σ (fun i => congr U Y i i)

end AuxNs4386.AuxNs1531
