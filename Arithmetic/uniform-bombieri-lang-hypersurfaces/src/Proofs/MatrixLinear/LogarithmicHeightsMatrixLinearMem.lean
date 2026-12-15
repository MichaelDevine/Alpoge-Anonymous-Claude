import Proofs.AbelianHeights.LogarithmicHeightsAbelianHeightsEq

noncomputable section

namespace Arithmetic2.LogarithmicHeights

open MvPolynomial HeightTransfer V.SchemeSetting

variable {M : ℕ} (X : ConvexMeasureIncNs M)

theorem matrix_linear_mem_lem_2056 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O)
    {a : X.K} (ha : IsAlgebraic ℚ a) : a ∈ O := by
  let : Algebra ℚ O := ((algebraMap ℚ X.K).codRestrict O hO).toAlgebra
  have : IsScalarTower ℚ O X.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (ha.isIntegral.tower_top (A := O))
  exact hy ▸ y.2

theorem matrix_det_val_iff_lem_2 (u : Fin X.n → X.K) :
    X.combinatorics_graph_le_lem_16 u = (Matrix.of fun i j => X.D j (u i)).det * (∏ i, u i)⁻¹ := by
  have h : (Matrix.of fun i j => X.D j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => X.D j (u i) := by
    ext i j
    simp [Matrix.diagonal_mul, div_eq_inv_mul]
  rw [ConvexMeasureIncNs.combinatorics_graph_le_lem_16, h, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, mul_comm]

theorem witt_subspace_exists_lem_6 (O : ValuationSubring X.K) {t m : ℕ} (c : Fin t → X.K) (hc : ∀ a, c a ∈ O)
    (z : Fin t → Fin m → Fin X.n → X.K) (P : (Fin X.n → X.K) → Prop) (hP : P fun _ => 1)
    (hz : ∀ a e, P (z a e)) :
    ∃ u, P u ∧ O.valuation (∑ a, c a * ∏ e, X.combinatorics_graph_le_lem_16 (z a e)) ≤ O.valuation (X.combinatorics_graph_le_lem_16 u) ^ m := by
  classical
  by_cases coeff_ne_zero_of_val_lem : Nonempty (Fin t × Fin m)
  · obtain ⟨⟨a₀, e₀⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin t × Fin m => O.valuation (X.combinatorics_graph_le_lem_16 (z p.1 p.2))) Finset.univ_nonempty
    refine ⟨z a₀ e₀, hz a₀ e₀, Valuation.map_sum_le _ fun a _ => ?_⟩
    rw [map_mul, map_prod]
    calc O.valuation (c a) * ∏ e, O.valuation (X.combinatorics_graph_le_lem_16 (z a e)) ≤
          1 * ∏ _e : Fin m, O.valuation (X.combinatorics_graph_le_lem_16 (z a₀ e₀)) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (hc a))
            (Finset.prod_le_prod fun e _ => hmax (a, e) (Finset.mem_univ _))
      _ = _ := by rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · refine ⟨fun _ => 1, hP, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Fin.prod_univ_zero, mul_one, pow_zero]
      exact Valuation.map_sum_le _ fun a _ => (O.valuation_le_one_iff _).2 (hc a)
    · have ht : t = 0 := by
        by_contra ht
        exact coeff_ne_zero_of_val_lem ⟨(⟨0, Nat.pos_of_ne_zero ht⟩, ⟨0, hm⟩)⟩
      subst ht
      simp

theorem matrix_linear_eq_lem_3818 : IsAbelianHeightsEqPred214 := by
  intro hF M r N s d X B k _ _ _ g x _ diff_on_diff_exists_lem_8 hoff
  obtain ⟨-, m, ω, ⟨h_step_hyp_2520, h, hh, h_log_height_hyp_26⟩, hω⟩ := diff_on_diff_exists_lem_8
  obtain ⟨ev, hinj, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hF k X.K X.n m X.D
  have h0 : ev (ω 0) ≠ 0 := fun h0 => h_step_hyp_2520 (hinj (h0.trans (map_zero ev).symm))
  refine ⟨m, fun i => ev (ω i), ?_, fun i O b hb => ?_⟩
  · have h_eq_hyp_4880 : (fun i : Fin X.n => ev (ω i.succ) / ev (ω 0)) = h := by
      funext i
      rw [h_log_height_hyp_26, map_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
    rw [h_eq_hyp_4880]
    exact hh.restrictScalars (algebraMap ℚ k).injective
  · have hk : ∀ a : k, algebraMap k X.K a ∈ O := fun a => matrix_linear_mem_lem_2056 X hb.1
      (by simpa using ((Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k X.K)).isAlgebraic)
    obtain ⟨t, c, z, hc, hz, h_step_hyp_12738⟩ := hω i O hk
    have zmodDef_48 : ev (ω i) = ∑ a, c a * ∏ e, X.combinatorics_graph_le_lem_16 (z a e) := by
      rw [h_step_hyp_12738, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, matrix_linear_eq_of_mvpoly_poly_lem_12, smul_eq_mul]
      simp only [matrix_det_val_iff_lem_2, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
      ring
    obtain ⟨u, ⟨hu0, hU⟩, hle⟩ := witt_subspace_exists_lem_6 X O c hc z
      (fun u => (∀ l, u l ≠ 0) ∧ (MatrixLinearNs2764 X B O b → ∀ l, O.valuation (u l) = 1))
      ⟨fun _ => one_ne_zero, fun _ _ => map_one _⟩
      (fun a e => ⟨fun l => (hz a e l).1, fun ho l => (hz a e l).2 (hoff O b hb ho)⟩)
    refine ⟨u, hu0, ?_, hU⟩
    change O.valuation (ev (ω i)) ≤ _
    rw [zmodDef_48]
    exact hle

end Arithmetic2.LogarithmicHeights
