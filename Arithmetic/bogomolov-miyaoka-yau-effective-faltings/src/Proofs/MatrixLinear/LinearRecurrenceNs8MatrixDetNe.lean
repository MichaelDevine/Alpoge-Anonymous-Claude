import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

namespace MatrixLinearNs2166

open Matrix Module

variable {k J : Type} [Field k] {r : ℕ}

theorem matrix_det_ne_zero_lem_44 [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) :
    ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0 := by
  classical
  have hrk : A.rank = r := by
    simpa using LinearIndependent.rank_matrix (M := A) h
  have htop : Submodule.span k (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrk, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' k A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Basis κ k (Fin r → k) := Basis.mk hli (by rw [mvpoly_poly_submodule_exists_lem_6, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent k (A.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero

theorem lin_indep_prop_of_matrix_det_lem (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (h : (A.submatrix id σ).det ≠ 0) : LinearIndependent k A := by
  have hu : IsUnit (A.submatrix id σ) := (Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit
  have artin_galois_le_lem_3434 : LinearIndependent k (A.submatrix id σ).row := linearIndependent_rows_iff_isUnit.mpr hu
  exact LinearIndependent.of_comp (LinearMap.funLeft k k σ) artin_galois_le_lem_3434

variable (v : AbsoluteValue k ℝ) (ω : J → ℝ)

theorem supp_tot_deg_le_of_mvpoly_poly_lem_4 [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J) :
    v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ detProdDef v A ω :=
  le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    (Finite.bddAbove_range _) σ

theorem det_eq_of_matrix_lem_242 (g : Matrix (Fin r) (Fin r) k) (A : Matrix (Fin r) J k) :
    detProdDef v (g * A) ω = v g.det * detProdDef v A ω := by
  unfold detProdDef
  rw [Real.mul_iSup_of_nonneg (v.nonneg _)]
  congr 1
  ext σ
  have hs : (g * A).submatrix id σ = g * A.submatrix id σ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hs, det_mul, map_mul, mul_assoc]

theorem val_exists_of_prime_spectrum_lem_2 [Fintype J] (A : Matrix (Fin r) J k) :
    (∃ σ : Fin r → J, detProdDef v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ detProdDef v A ω = 0 := by
  rcases isEmpty_or_nonempty (Fin r → J) with h | h
  · exact Or.inr (Real.iSup_of_isEmpty _)
  · obtain ⟨σ, hσ⟩ :=
      exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    exact Or.inl ⟨σ, hσ.symm⟩

theorem lin_indep_matrix_le_lem_2 (A : Matrix (Fin r) J k) : 1 ≤ coreArithmeticDef_98 v A ω :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (le_max_left _ _)

theorem matrix_linear_lt_of_lin_indep_matrix_lem [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) (hω : ∀ j, 0 < ω j) :
    0 < detProdDef v A ω := by
  obtain ⟨σ, hσ⟩ := matrix_det_ne_zero_lem_44 A h
  exact (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => hω (σ j))).trans_le (supp_tot_deg_le_of_mvpoly_poly_lem_4 v ω A σ)

end MatrixLinearNs2166

open MatrixLinearNs2166 in
theorem matrixDef_912 : IsArtinGaloisEqPred684 := fun _ _ _ _ _ A =>
  ⟨⟨matrix_det_ne_zero_lem_44 A, fun ⟨σ, h⟩ => lin_indep_prop_of_matrix_det_lem A σ h⟩,
    fun v ω _ => ⟨fun g => det_eq_of_matrix_lem_242 v ω g A, supp_tot_deg_le_of_mvpoly_poly_lem_4 v ω A, lin_indep_matrix_le_lem_2 v ω A, val_exists_of_prime_spectrum_lem_2 v ω A,
      matrix_linear_lt_of_lin_indep_matrix_lem v ω A⟩⟩

end Arithmetic2.Parshin.LinearRecurrenceNs8
