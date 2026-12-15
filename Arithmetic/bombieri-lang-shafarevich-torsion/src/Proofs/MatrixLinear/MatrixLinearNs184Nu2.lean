import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Matrix

namespace X

variable {L : Type} [Field L]

noncomputable def nu_2 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L)
    (i : ι) : ℝ :=
  ⨆ l, v (M i l)

noncomputable def PolynomialRingsNs30 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) : ℝ :=
  ∑ i, Real.log (nu_2 v M i) - Real.log (v M.det)

noncomputable def matrixLinearDef_800 (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (r.factorial : ℝ) * (r : ℝ) ^ r

noncomputable def IsAbelianHeightsLePred24 (v : AbsoluteValue L ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (n : ℝ)

lemma matrix_linear_eq_lem_10098 {v : AbsoluteValue L ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean ⇑v) (n : ℕ) :
    IsAbelianHeightsLePred24 v n = 1 := by
  simp [IsAbelianHeightsLePred24, core_arithmetic_eq_lem_15176]

lemma matrix_linear_eq_lem_4392 {v : AbsoluteValue L ℝ} (core_arithmetic_eq_lem_15176 : ¬ IsNonarchimedean ⇑v) (n : ℕ) :
    IsAbelianHeightsLePred24 v n = n := by
  simp [IsAbelianHeightsLePred24, core_arithmetic_eq_lem_15176]

lemma matrix_linear_le_lem_610 (v : AbsoluteValue L ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ IsAbelianHeightsLePred24 v n := by
  by_cases core_arithmetic_eq_lem_15176 : IsNonarchimedean ⇑v
  · rw [matrix_linear_eq_lem_10098 core_arithmetic_eq_lem_15176]
  · rw [matrix_linear_eq_lem_4392 core_arithmetic_eq_lem_15176]
    exact_mod_cast hn

lemma matrix_linear_le_lem_180 (v : AbsoluteValue L ℝ) (r : ℕ) : matrixLinearDef_800 v r = IsAbelianHeightsLePred24 v r.factorial * IsAbelianHeightsLePred24 v r ^ r := by
  by_cases core_arithmetic_eq_lem_15176 : IsNonarchimedean ⇑v
  · simp [matrixLinearDef_800, IsAbelianHeightsLePred24, core_arithmetic_eq_lem_15176]
  · simp [matrixLinearDef_800, IsAbelianHeightsLePred24, core_arithmetic_eq_lem_15176]

lemma matrix_linear_lt_lem_314 (v : AbsoluteValue L ℝ) {r : ℕ} (hr : 1 ≤ r) : 0 < matrixLinearDef_800 v r := by
  rw [matrix_linear_le_lem_180]
  have h1 := matrix_linear_le_lem_610 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
  have h2 := matrix_linear_le_lem_610 v hr
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma matrix_linear_le_of_matrix_lem_44 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι) :
    0 ≤ nu_2 v M i :=
  Real.iSup_nonneg_of_nonnegHomClass v (M i)

lemma matrix_linear_le_of_matrix_lem_72 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι)
    (l : κ) : v (M i l) ≤ nu_2 v M i :=
  Finite.le_ciSup_of_le l le_rfl

lemma matrix_linear_lt_of_matrix_det_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) (i : ι) : 0 < nu_2 v M i := by
  by_contra h
  apply hM
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  by_contra hl
  exact h (lt_of_lt_of_le (v.pos hl) (matrix_linear_le_of_matrix_lem_72 v M i l))

lemma card_sum_le_lem_156 {β : Type} (v : AbsoluteValue L ℝ) (s : Finset β) (f : β → L) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ x ∈ s, v (f x) ≤ B) :
    v (∑ x ∈ s, f x) ≤ IsAbelianHeightsLePred24 v s.card * B := by
  by_cases core_arithmetic_eq_lem_15176 : IsNonarchimedean ⇑v
  · rw [matrix_linear_eq_lem_10098 core_arithmetic_eq_lem_15176, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    · exact (IsNonarchimedean.apply_sum_le_sup core_arithmetic_eq_lem_15176 hs).trans (Finset.sup'_le hs _ h)
  · rw [matrix_linear_eq_lem_4392 core_arithmetic_eq_lem_15176]
    calc v (∑ x ∈ s, f x) ≤ ∑ x ∈ s, v (f x) := v.sum_le s f
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma det_card_le_of_matrix_prod_lem {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (N : Matrix ι ι L) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ σ : Equiv.Perm ι, ∏ i, v (N i (σ i)) ≤ B) :
    v N.det ≤ IsAbelianHeightsLePred24 v (Fintype.card ι).factorial * B := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have key := card_sum_le_lem_156 v Finset.univ
    (fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) B hB (by
      intro σ _
      have hs : v (Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) = v (∏ i, Nᵀ (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hs, map_prod]
      simpa [Matrix.transpose_apply] using h σ)
  simpa [Finset.card_univ, Fintype.card_perm] using key

lemma matrix_det_ne_zero_of_sum_lem_12 {α κ : Type} [Fintype κ] [DecidableEq κ] (u : α → κ → L)
    (hu : ∀ c : κ → L, (∀ x, ∑ b, u x b * c b = 0) → c = 0) :
    ∃ g : κ → α, Function.Injective g ∧ (Matrix.of fun a b => u (g a) b).det ≠ 0 := by
  classical
  have h_mem_hyp_2074 : Submodule.span L (Set.range u) = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨φ, hφ, mvpoly_poly_coeff_eq_lem_106⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr coeff_ne_zero_of_val_lem) inferInstance
    apply hφ
    have hc : (fun b : κ => φ (fun j => if b = j then 1 else 0)) = 0 := by
      apply hu
      intro x
      have hx : φ (u x) = 0 := by
        have hmem : φ (u x) ∈ (Submodule.span L (Set.range u)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rw [mvpoly_poly_coeff_eq_lem_106] at hmem
        exact (Submodule.mem_bot L).mp hmem
      rw [LinearMap.pi_apply_eq_sum_univ φ (u x)] at hx
      simpa [smul_eq_mul] using hx
    apply LinearMap.ext
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [fun b => congrFun hc b]
  obtain ⟨κ', a, ha, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' L u
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, mvpoly_poly_submodule_exists_lem_6, h_mem_hyp_2074, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent L (Matrix.of fun i b => u ((a ∘ e) i) b).row :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h_lin_indep_hyp_58
  exact h_lin_indep_hyp_58.ne_zero

end X

variable {L : Type} [Field L]

theorem PolynomialRingsNs1846 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (S : Matrix ι κ L)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a)) :
    ∃ g : κ → ι, Function.Injective g ∧ (S.submatrix g id).det ≠ 0 ∧
      ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1 := by
  classical
  obtain ⟨matrixLinearDef_936, hg0, h_matrix_det_eq_zero_hyp⟩ := X.matrix_det_ne_zero_of_sum_lem_12 (fun l : ι => S l) (by
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hS) c (by
      funext l
      simpa [Finset.sum_apply, mul_comm] using hc l)
    funext b
    exact h0 b)
  let F : (κ ↪ ι) → ℝ := fun e => v (S.submatrix e id).det
  have : Nonempty (κ ↪ ι) := ⟨⟨matrixLinearDef_936, hg0⟩⟩
  obtain ⟨e0, he0⟩ := Finite.exists_max F
  have hpos : 0 < F e0 := lt_of_lt_of_le (v.pos h_matrix_det_eq_zero_hyp) (he0 ⟨matrixLinearDef_936, hg0⟩)
  have hA : (S.submatrix e0 id).det ≠ 0 := fun h => by simp [F, h] at hpos
  refine ⟨e0, e0.injective, hA, ?_⟩
  intro l a
  set A := S.submatrix e0 id with h_step_hyp_60346
  set X := S * A⁻¹ with h_step_hyp_53260
  have h_step_hyp_31534 : X * A = S := by
    rw [h_step_hyp_53260, Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_one]
  have artin_galois_le_lem_3434 : S l = ∑ b, X l b • A b := by
    funext k
    rw [← h_step_hyp_31534]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h_det_eq_hyp_6 : (A.updateRow a (S l)).det = X l a * A.det := by
    rw [artin_galois_le_lem_3434, Matrix.det_updateRow_sum, smul_eq_mul]
  have hsub : A.updateRow a (S l) = S.submatrix (Function.update (⇑e0) a l) id := by
    ext i k
    by_cases h : i = a
    · subst h
      simp
    · simp [h_step_hyp_60346, Matrix.updateRow_apply, h]
  have hle : v (A.updateRow a (S l)).det ≤ v A.det := by
    rw [hsub]
    by_cases hinj : Function.Injective (Function.update (⇑e0) a l)
    · exact he0 ⟨_, hinj⟩
    · obtain ⟨i, i', hii, coeff_ne_zero_of_val_lem⟩ := Function.not_injective_iff.mp hinj
      rw [Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (by funext k; simp [hii])]
      simp
  rw [h_det_eq_hyp_6, map_mul] at hle
  have h_det_lt_hyp_2 : 0 < v A.det := v.pos hA
  by_contra hgt
  have h_lt_hyp_1384 := lt_of_not_ge hgt
  nlinarith

namespace X

lemma det_eq_lem_278 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M' : Matrix ι ι L) (S T T1 : Matrix ι κ L) (A' : Matrix κ κ L)
    (la' : ι → L) (a' : ℝ) (g : κ → ι) (hg : Function.Injective g) (hι : 1 ≤ Fintype.card ι)
    (val_fld_5822 : ∀ l b, v (T1 l b) ≤ 1) (hT : T = T1 * A')
    (h_step_hyp_39964 : M' * S = diagonal la' * M' * T)
    (h_step_hyp_49148 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    v M'.det * v (S.submatrix g id).det ≤
      matrixLinearDef_800 v (Fintype.card ι) * a' * (∏ i, nu_2 v M' i) * v A'.det := by
  classical
  subst hT
  let C := {j : ι // j ∉ Set.range g}
  have hinj : Function.Injective (Sum.elim g (Subtype.val : C → ι)) :=
    Function.Injective.sumElim hg Subtype.val_injective (fun a j h => j.2 ⟨a, h⟩)
  have hsurj : Function.Surjective (Sum.elim g (Subtype.val : C → ι)) := by
    intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨a, rfl⟩ := h
      exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
  let e : κ ⊕ C ≃ ι := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have h_step_hyp_15826 : ∀ b, e (Sum.inl b) = g b := fun b => rfl
  have h_step_hyp_9188 : ∀ j : C, e (Sum.inr j) = j.1 := fun j => rfl
  have h_step_hyp_14542 : ∀ b, e.symm (g b) = Sum.inl b := fun b => by
    rw [Equiv.symm_apply_eq]; rfl
  have h_step_hyp_12518 : ∀ j : C, e.symm j.1 = Sum.inr j := fun j => by
    rw [Equiv.symm_apply_eq]; rfl
  let E : Matrix ι C L := Matrix.of fun l j => if l = j.1 then 1 else 0
  let P : Matrix ι (κ ⊕ C) L := fromCols S E
  have hP : (P.submatrix id e.symm).det = (S.submatrix g id).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have h_eq_hyp_4536 : (P.submatrix id e.symm).submatrix e e =
        fromBlocks (S.submatrix g id) 0 (S.submatrix Subtype.val id) (1 : Matrix C C L) := by
      ext (b | j) (b' | k)
      · simp [P, h_step_hyp_15826, h_step_hyp_14542]
      · have coeff_ne_zero_of_val_lem : g b ≠ k.1 := fun h => k.2 ⟨b, h⟩
        simp [P, E, h_step_hyp_15826, coeff_ne_zero_of_val_lem]
      · simp [P, h_step_hyp_9188]
      · simp [P, E, h_step_hyp_9188, h_step_hyp_12518, Matrix.one_apply]
        exact if_congr Subtype.ext_iff.symm rfl rfl
    rw [h_eq_hyp_4536, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let MatrixLinearNs996 : Matrix ι (κ ⊕ C) L := fromCols (diagonal la' * M' * T1) (M' * E)
  let B : Matrix (κ ⊕ C) (κ ⊕ C) L := fromBlocks A' 0 0 1
  have h_le_hyp_6798 : M' * P = MatrixLinearNs996 * B := by
    simp only [P, MatrixLinearNs996, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, h_step_hyp_39964]
    simp [Matrix.mul_assoc]
  have diff_det_eq_of_matrix_lem_6 : M'.det * (S.submatrix g id).det = (MatrixLinearNs996.submatrix id e.symm).det * A'.det := by
    have h1 : M' * P.submatrix id e.symm = (M' * P).submatrix id e.symm := by
      ext i c
      simp [Matrix.mul_apply]
    have h2 : (MatrixLinearNs996 * B).submatrix id e.symm =
        MatrixLinearNs996.submatrix id e.symm * B.submatrix e.symm e.symm :=
      Matrix.submatrix_mul MatrixLinearNs996 B id e.symm e.symm e.symm.bijective
    have h3 : (B.submatrix e.symm e.symm).det = A'.det := by
      rw [Matrix.det_submatrix_equiv_self e.symm B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
        mul_one]
    rw [← hP, ← Matrix.det_mul, h1, h_le_hyp_6798, h2, Matrix.det_mul, h3]
  have hentry : ∀ i c, v (MatrixLinearNs996.submatrix id e.symm i c) ≤
      (if c ∈ Set.range g then v (la' i) * IsAbelianHeightsLePred24 v (Fintype.card ι) else 1) * nu_2 v M' i := by
    intro i c
    by_cases hc : c ∈ Set.range g
    · rw [if_pos hc]
      obtain ⟨b, rfl⟩ := hc
      have zmodDef_48 : MatrixLinearNs996.submatrix id e.symm i (g b) = la' i * (M' * T1) i b := by
        simp [MatrixLinearNs996, h_step_hyp_14542, Matrix.mul_assoc, Matrix.diagonal_mul]
      rw [zmodDef_48, map_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
      have hs := card_sum_le_lem_156 v Finset.univ (fun l => M' i l * T1 l b) (nu_2 v M' i)
        (matrix_linear_le_of_matrix_lem_44 v M' i) (by
          intro l _
          rw [map_mul]
          calc v (M' i l) * v (T1 l b) ≤ nu_2 v M' i * 1 :=
                mul_le_mul (matrix_linear_le_of_matrix_lem_72 v M' i l) (val_fld_5822 l b) (v.nonneg _) (matrix_linear_le_of_matrix_lem_44 v M' i)
            _ = nu_2 v M' i := mul_one _)
      simpa [Matrix.mul_apply, Finset.card_univ] using hs
    · rw [if_neg hc, one_mul]
      have zmodDef_48 : MatrixLinearNs996.submatrix id e.symm i c = M' i c := by
        have h' := h_step_hyp_12518 ⟨c, hc⟩
        simp [MatrixLinearNs996, E, h', Matrix.mul_apply]
      rw [zmodDef_48]
      exact matrix_linear_le_of_matrix_lem_72 v M' i c
  have h_step_hyp_20092 : ∀ σ : Equiv.Perm ι,
      (Finset.univ.filter (fun i => σ i ∈ Set.range g)).card = Fintype.card κ := by
    intro σ
    have mvpoly_poly_coeff_eq_lem_106 : Finset.univ.filter (fun i => σ i ∈ Set.range g) =
        (Finset.univ.map ⟨g, hg⟩).map σ.symm.toEmbedding := by
      ext i
      simp
    rw [mvpoly_poly_coeff_eq_lem_106, Finset.card_map, Finset.card_map, Finset.card_univ]
  have h_lt_hyp_2124 : 0 ≤ a' :=
    le_trans (Finset.prod_nonneg fun i _ => v.nonneg _) (h_step_hyp_49148 _ (h_step_hyp_20092 1))
  have hc1 := matrix_linear_le_lem_610 v hι
  have h_prod_le_hyp_2 : 0 ≤ ∏ i, nu_2 v M' i := Finset.prod_nonneg fun i _ => matrix_linear_le_of_matrix_lem_44 v M' i
  have h_le_hyp_6536 : 0 ≤ IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card κ := pow_nonneg (by linarith) _
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ σ : Equiv.Perm ι, ∏ i, v (MatrixLinearNs996.submatrix id e.symm i (σ i)) ≤
      a' * IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu_2 v M' i := by
    intro σ
    calc ∏ i, v (MatrixLinearNs996.submatrix id e.symm i (σ i))
        ≤ ∏ i, (if σ i ∈ Set.range g then v (la' i) * IsAbelianHeightsLePred24 v (Fintype.card ι) else 1) *
            nu_2 v M' i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hentry i (σ i))
      _ = (∏ i ∈ Finset.univ.filter (fun i => σ i ∈ Set.range g), v (la' i)) *
            IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu_2 v M' i := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_mul_distrib,
            Finset.prod_const, h_step_hyp_20092 σ]
      _ ≤ a' * IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu_2 v M' i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (h_step_hyp_49148 _ (h_step_hyp_20092 σ)) h_le_hyp_6536) h_prod_le_hyp_2
  have hB0 : 0 ≤ a' * IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu_2 v M' i :=
    mul_nonneg (mul_nonneg h_lt_hyp_2124 h_le_hyp_6536) h_prod_le_hyp_2
  have h_eq_hyp_2766 := det_card_le_of_matrix_prod_lem v (MatrixLinearNs996.submatrix id e.symm) _ hB0 mvpoly_poly_tot_deg_le_lem_206
  have hk : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have deriv_coeff_nat_deg_le_lem_6 : IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card κ ≤
      IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card ι := pow_le_pow_right₀ hc1 hk
  have hf1 := matrix_linear_le_lem_610 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card ι)))
  have hbound : v (MatrixLinearNs996.submatrix id e.symm).det ≤ matrixLinearDef_800 v (Fintype.card ι) * a' * ∏ i, nu_2 v M' i := by
    rw [matrix_linear_le_lem_180]
    calc v (MatrixLinearNs996.submatrix id e.symm).det
        ≤ IsAbelianHeightsLePred24 v (Fintype.card ι).factorial *
            (a' * IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, nu_2 v M' i) := h_eq_hyp_2766
      _ ≤ IsAbelianHeightsLePred24 v (Fintype.card ι).factorial *
            (a' * IsAbelianHeightsLePred24 v (Fintype.card ι) ^ Fintype.card ι * ∏ i, nu_2 v M' i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 h_lt_hyp_2124) h_prod_le_hyp_2
      _ = _ := by ring
  calc v M'.det * v (S.submatrix g id).det = v (MatrixLinearNs996.submatrix id e.symm).det * v A'.det := by
        rw [← map_mul, ← map_mul, diff_det_eq_of_matrix_lem_6]
    _ ≤ matrixLinearDef_800 v (Fintype.card ι) * a' * (∏ i, nu_2 v M' i) * v A'.det :=
        mul_le_mul_of_nonneg_right hbound (v.nonneg _)

end X

theorem PolynomialRingsNs1210 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M M' : Matrix ι ι L) (S T : Matrix ι κ L)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a))
    (hT : LinearIndependent L (fun a : κ => fun l : ι => T l a))
    (la la' : ι → L) (val_fld_1746 : M * S = diagonal la * M * T)
    (h_step_hyp_39964 : M' * S = diagonal la' * M' * T) (a a' : ℝ) (ha : 0 < a)
    (hk : 1 ≤ Fintype.card κ)
    (hla : ∀ I : Finset ι, I.card = Fintype.card κ → a ≤ ∏ i ∈ I, v (la i))
    (h_step_hyp_49148 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤
      X.PolynomialRingsNs30 v M + X.PolynomialRingsNs30 v M' + 2 * Real.log (X.matrixLinearDef_800 v (Fintype.card ι)) := by
  classical
  obtain ⟨g, hg, hA, hS1⟩ := PolynomialRingsNs1846 v S hS
  obtain ⟨g', hg', hA', val_fld_5822⟩ := PolynomialRingsNs1846 v T hT
  have h_card_le_hyp_96 : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hι : 1 ≤ Fintype.card ι := le_trans hk h_card_le_hyp_96
  have h_step_hyp_30506 : S = (S * (S.submatrix g id)⁻¹) * S.submatrix g id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  have h_step_hyp_61742 : T = (T * (T.submatrix g' id)⁻¹) * T.submatrix g' id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA'), Matrix.mul_one]
  have h_ne_zero_hyp_586 : ∀ i, la i ≠ 0 := by
    intro i hi
    obtain ⟨J, matrix_eq_zero_lem_168, h_mem_hyp_1720⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
      (n := Fintype.card κ - 1) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    have h_step_hyp_1844 : i ∉ J := fun h => by simpa using matrix_eq_zero_lem_168 h
    have hc : (insert i J).card = Fintype.card κ := by
      rw [Finset.card_insert_of_notMem h_step_hyp_1844, h_mem_hyp_1720]; omega
    have h := hla _ hc
    rw [Finset.prod_insert h_step_hyp_1844, hi, map_zero, zero_mul] at h
    linarith
  have H1 := X.det_eq_lem_278 v M' S T (T * (T.submatrix g' id)⁻¹) (T.submatrix g' id) la' a' g hg hι
    val_fld_5822 h_step_hyp_61742 h_step_hyp_39964 h_step_hyp_49148
  have h_step_hyp_29554 : M * T = diagonal la⁻¹ * M * S := by
    have hd : diagonal la⁻¹ * diagonal la = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [h_ne_zero_hyp_586 i]
    rw [Matrix.mul_assoc, val_fld_1746, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  have h_step_hyp_45376 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la⁻¹ i) ≤ a⁻¹ := by
    intro I hI
    have hinv : ∏ i ∈ I, v (la⁻¹ i) = (∏ i ∈ I, v (la i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp [map_inv₀]
    rw [hinv]
    exact inv_anti₀ ha (hla I hI)
  have H2 := X.det_eq_lem_278 v M T S (S * (S.submatrix g id)⁻¹) (S.submatrix g id) la⁻¹ a⁻¹ g' hg' hι
    hS1 h_step_hyp_30506 h_step_hyp_29554 h_step_hyp_45376
  have h_det_lt_hyp_2 := v.pos hA
  have h_eq_hyp_7628 := v.pos hA'
  have h_eq_hyp_2232 := v.pos hM
  have h_eq_hyp_1102 := v.pos hM'
  have hP : 0 < ∏ i, X.nu_2 v M i := Finset.prod_pos fun i _ => X.matrix_linear_lt_of_matrix_det_lem_2 v M hM i
  have hP' : 0 < ∏ i, X.nu_2 v M' i :=
    Finset.prod_pos fun i _ => X.matrix_linear_lt_of_matrix_det_lem_2 v M' hM' i
  have hka := X.matrix_linear_lt_lem_314 v hι
  have hK2 : 0 < X.matrixLinearDef_800 v (Fintype.card ι) ^ 2 := pow_pos hka 2
  have h_step_hyp_9322 : 0 < X.matrixLinearDef_800 v (Fintype.card ι) ^ 2 * a⁻¹ := mul_pos hK2 (inv_pos.mpr ha)
  have h_le_hyp_5894 : 0 < X.matrixLinearDef_800 v (Fintype.card ι) ^ 2 * a⁻¹ * ∏ i, X.nu_2 v M i := mul_pos h_step_hyp_9322 hP
  have hQ : 0 < X.matrixLinearDef_800 v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.nu_2 v M i) * ∏ i, X.nu_2 v M' i :=
    mul_pos h_le_hyp_5894 hP'
  have key : (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det) ≤
      (a' * (X.matrixLinearDef_800 v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.nu_2 v M i) * ∏ i, X.nu_2 v M' i)) *
        (v (S.submatrix g id).det * v (T.submatrix g' id).det) := by
    have h := mul_le_mul H1 H2 (mul_nonneg (v.nonneg _) (v.nonneg _))
      (le_trans (mul_nonneg (v.nonneg _) (v.nonneg _)) H1)
    calc (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det)
        = (v M'.det * v (S.submatrix g id).det) * (v M.det * v (T.submatrix g' id).det) := by
          ring
      _ ≤ _ := h
      _ = _ := by ring
  have core_arithmetic_eq_of_matrix_lem_356 := le_of_mul_le_mul_right key (mul_pos h_det_lt_hyp_2 h_eq_hyp_7628)
  have hlhs : 0 < v M.det * v M'.det := mul_pos h_eq_hyp_2232 h_eq_hyp_1102
  have ha' : 0 < a' := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hQ.le
    linarith
  have diff_on_diff_exists_lem_8 := Real.log_le_log hlhs core_arithmetic_eq_of_matrix_lem_356
  rw [Real.log_mul h_eq_hyp_2232.ne' h_eq_hyp_1102.ne', Real.log_mul ha'.ne' hQ.ne', Real.log_mul h_le_hyp_5894.ne' hP'.ne',
    Real.log_mul h_step_hyp_9322.ne' hP.ne', Real.log_mul hK2.ne' (inv_pos.mpr ha).ne', Real.log_pow,
    Real.log_inv, Real.log_prod (fun i _ => (X.matrix_linear_lt_of_matrix_det_lem_2 v M hM i).ne'),
    Real.log_prod (fun i _ => (X.matrix_linear_lt_of_matrix_det_lem_2 v M' hM' i).ne')] at diff_on_diff_exists_lem_8
  unfold X.PolynomialRingsNs30
  push_cast at diff_on_diff_exists_lem_8
  linarith

end MatrixLinearNs184
