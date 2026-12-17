import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

namespace MatrixDetNs38

open Matrix Module

variable {k J : Type} [Field k] {r : ℕ}

theorem det_ne_zero_lem_26 [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) :
    ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0 := by
  classical
  have hrk : A.rank = r := by
    simpa using LinearIndependent.rank_matrix (M := A) h
  have htop : Submodule.span k (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrk, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, aux_sym_2720, hli⟩ := exists_linearIndependent' k A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Basis κ k (Fin r → k) := Basis.mk hli (by rw [aux_sym_2720, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent k (A.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero

theorem lin_indep_of_matrix_det_lem_3 (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (h : (A.submatrix id σ).det ≠ 0) : LinearIndependent k A := by
  have hu : IsUnit (A.submatrix id σ) := (Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit
  have aux_sym_10077 : LinearIndependent k (A.submatrix id σ).row := linearIndependent_rows_iff_isUnit.mpr hu
  exact LinearIndependent.of_comp (LinearMap.funLeft k k σ) aux_sym_10077

variable (v : AbsoluteValue k ℝ) (ω : J → ℝ)

theorem aux_sym_5917 [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J) :
    v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ detISupProdDef v A ω :=
  le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    (Finite.bddAbove_range _) σ

theorem det_eq_of_matrix_lem_44 (g : Matrix (Fin r) (Fin r) k) (A : Matrix (Fin r) J k) :
    detISupProdDef v (g * A) ω = v g.det * detISupProdDef v A ω := by
  unfold detISupProdDef
  rw [Real.mul_iSup_of_nonneg (v.nonneg _)]
  congr 1
  ext σ
  have hs : (g * A).submatrix id σ = g * A.submatrix id σ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hs, det_mul, map_mul, mul_assoc]

theorem aux_sym_2388 [Fintype J] (A : Matrix (Fin r) J k) :
    (∃ σ : Fin r → J, detISupProdDef v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ detISupProdDef v A ω = 0 := by
  rcases isEmpty_or_nonempty (Fin r → J) with h | h
  · exact Or.inr (Real.iSup_of_isEmpty _)
  · obtain ⟨σ, hσ⟩ :=
      exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    exact Or.inl ⟨σ, hσ.symm⟩

theorem le_of_matrix_lem_182 (A : Matrix (Fin r) J k) : 1 ≤ auxDef_245 v A ω :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (le_max_left _ _)

theorem lt_of_matrix_lin_indep_lem [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) (hω : ∀ j, 0 < ω j) :
    0 < detISupProdDef v A ω := by
  obtain ⟨σ, hσ⟩ := det_ne_zero_lem_26 A h
  exact (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => hω (σ j))).trans_le (aux_sym_5917 v ω A σ)

end MatrixDetNs38

open MatrixDetNs38 in
theorem aux_decl_1017 : auxDef_4262 := fun _ _ _ _ _ A =>
  ⟨⟨det_ne_zero_lem_26 A, fun ⟨σ, h⟩ => lin_indep_of_matrix_det_lem_3 A σ h⟩,
    fun v ω _ => ⟨fun g => det_eq_of_matrix_lem_44 v ω g A, aux_sym_5917 v ω A, le_of_matrix_lem_182 v ω A, aux_sym_2388 v ω A,
      lt_of_matrix_lin_indep_lem v ω A⟩⟩

end aux_sym_5167.AuxNs6225.aux_sym_170
