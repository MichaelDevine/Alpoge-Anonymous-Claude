module
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs2526

open Matrix

theorem det_ne_zero_of_lin_indep_matrix_lem_10 {K : Type} [Field K] {m : Type} [Fintype m] {n : ℕ}
    (N : Matrix m (Fin n) K) (hN : LinearIndependent K Nᵀ) :
    ∃ r : Fin n → m, (N.submatrix r id).det ≠ 0 := by
  classical
  have hrank : N.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card (show LinearIndependent K N.col from hN)).trans (Fintype.card_fin n)
  have h_mem_hyp_2074 : Submodule.span K (Set.range N) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank K (Submodule.span K (Set.range N.row)) = n := N.rank_eq_finrank_span_row.symm.trans hrank
    rw [Module.finrank_fin_fun]
    exact h1
  obtain ⟨κ, a, ha, h_eq_hyp_4730, hli⟩ := exists_linearIndependent' (K := K) N
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ K (Fin n → K) := Module.Basis.mk hli (h_eq_hyp_4730.trans h_mem_hyp_2074).ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent K fun i => (N.submatrix (a ∘ e) id) i := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

theorem matrix_eq_lem_2840 : PolynomialRingsStruct286 := by
  intro K _ _ c s δ D ξ h
  let M : Matrix (Fin c ⊕ Fin s) (Fin c ⊕ Fin s) K := Matrix.of fun i j => Sum.elim δ D j (ξ i) / ξ i
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := h
  have hcols : LinearIndependent K fun j => Mᵀ j :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6))
  obtain ⟨r, hr⟩ := det_ne_zero_of_lin_indep_matrix_lem_10 (M.submatrix id Sum.inr)
    (hcols.comp Sum.inr Sum.inr_injective)
  exact ⟨r, hr⟩

end Arithmetic2.V.MatrixLinearNs2526
