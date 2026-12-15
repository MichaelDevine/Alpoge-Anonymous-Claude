import Proofs.CoreArithmetic.AllDegreesFormCombinatoricsGraphLe
import Proofs.WittSubspace.AllDegreesFormExpLe360

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70 Arithmetic2.D.PolynomialRingsNs2298

private lemma abelian_heights_le_lem_1104 (a N : ℕ) : (64 : ℝ) * (a + N + 2) ≤ abelianHeightsDef_626 a N := by
  have h : 64 * (a + N + 2) ≤ abelianHeightsDef_626 a N := by
    unfold abelianHeightsDef_626
    have := Nat.le_self_pow (by norm_num : 8 ≠ 0) (a + N + 2)
    omega
  exact_mod_cast h

private lemma log_le_lem_1552 {a N : ℕ} {Λ E h K : ℝ} (ha : 1 ≤ a) (hΛ : 0 ≤ Λ) (hE : 1 ≤ E)
    (hK : 64 * ((a : ℝ) + N + 2) ≤ K) :
    4 * E + 2 ≤ K * (Λ + E) ∧ (N : ℝ) + Λ ≤ K * (Λ + E) ∧ Real.log 2 ≤ K * (Λ + E) ∧
      (N : ℝ) + a * N + Λ + a * (h + 2 * E + 1) ≤ a * (h + K * (Λ + E)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_le_hyp_12370 : 64 ≤ K := by linarith
  have hKN : 2 * (N : ℝ) + 3 ≤ K := by linarith
  have h_mem_hyp_370 : 64 * E ≤ K * E := mul_le_mul_of_nonneg_right h_le_hyp_12370 (by linarith)
  have h_le_hyp_94 : Λ ≤ K * Λ := le_mul_of_one_le_left hΛ (by linarith)
  have hK1 : K ≤ K * E := le_mul_of_one_le_right (by linarith) hE
  have matrix_linear_eq_lem_10958 : K * (Λ + E) = K * Λ + K * E := by ring
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have s1 : (a : ℝ) * (2 * N + 3) * E ≤ a * K * E := by
    have := mul_le_mul_of_nonneg_left hKN (by linarith : (0 : ℝ) ≤ a)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have s2 : Λ ≤ a * K * Λ := le_mul_of_one_le_left hΛ (by nlinarith)
  have witt_subspace_eq_lem_2272 : (N : ℝ) ≤ a * N := le_mul_of_one_le_left val_fld_4070 ha'
  have witt_subspace_eq_lem_3180 : (a : ℝ) * N ≤ a * N * E := le_mul_of_one_le_right (by positivity) hE
  have witt_subspace_le_lem_560 : (a : ℝ) ≤ a * E := le_mul_of_one_le_right (by linarith) hE
  have e1 : (a : ℝ) * (h + K * (Λ + E)) = a * h + a * K * Λ + a * K * E := by ring
  have e2 : (a : ℝ) * (2 * N + 3) * E = 2 * (a * N * E) + 2 * (a * E) + a * E := by ring
  rw [e1]
  linarith

theorem schemes_curves_prop_lem_1360 : IsMvpolyPolyInfPlaceExistsPred4 abelianHeightsDef_626 := by
  intro a N F _ _ G s t Λ ha hN hG h1t matrix_linear_exists_lem_288 polynomial_rings_eq_lem_2624
  obtain ⟨x, z, hx0, hz, hxw, hnx, hI⟩ := inf_place_ideal_norm_ideal_ne_zero_lem t polynomial_rings_eq_lem_2624
  obtain ⟨m₀, u₁, tensorLiouvilleDef_56, hm0, hrel, h_eq_hyp_9392⟩ := inf_place_le_of_ideal_norm_ideal_lem x z hx0 hI
  have infPlaceFinPlaceDiscrDef : 0 ≤ AbcStatement.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have val_fld_2826 : 1 ≤ finrankLogDef_14 F := finrank_le_lem_206
  obtain ⟨h_step_hyp_15620, h_log_norm_hyp_2, hlm, h_step_hyp_32658, h_step_hyp_33496⟩ := witt_subspace_le_of_inf_place_exp_lem_8 t polynomial_rings_eq_lem_2624 finrank_le_lem_222 infPlaceFinPlaceDiscrDef val_fld_2826 finrank_exp_le_lem_12
    x z m₀ u₁ tensorLiouvilleDef_56 hz hxw h_eq_hyp_9392 hrel
  have hM : (1 : ℝ) ≤ Real.exp (AbcStatement.ht t + 2 * finrankLogDef_14 F + 1) := Real.one_le_exp (by linarith)
  have h_step_hyp_48178 : house (x : F) ≤ Real.exp (AbcStatement.ht t + 2 * finrankLogDef_14 F + 1) :=
    (finrank_exp_le_lem_14 x).trans (Real.exp_le_exp.2 (by linarith))
  have h_step_hyp_58938 : house (z : F) ≤ Real.exp (AbcStatement.ht t + 2 * finrankLogDef_14 F + 1) :=
    (finrank_exp_le_lem_14 z).trans (Real.exp_le_exp.2 h_log_norm_hyp_2)
  obtain ⟨y, -, hy0, hyh⟩ := mvpoly_poly_eq_lem_1798 hG.form (by omega) hG.size matrix_linear_exists_lem_288 x z hz hM h_step_hyp_48178 h_step_hyp_58938
  have h_step_hyp_21018 := witt_subspace_le_of_exp_lem_2 y hG.nonneg (by linarith) hyh
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := log_le_lem_1552 (h := AbcStatement.ht t) ha hG.nonneg val_fld_2826 (abelian_heights_le_lem_1104 a N)
  have primeZmodDef_58 : a * N ≤ polynomialRingsDef_192 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ polynomial_rings_ne_zero_lem_12 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (polynomial_rings_ne_zero_lem_12 a N)]
  have core_arithmetic_eq_lem_1694 : 2 ≤ polynomialRingsDef_192 a N := by
    have : 2 ≤ a * N := by nlinarith
    omega
  refine ⟨m₀, ![x, y, z, u₁, tensorLiouvilleDef_56], ⟨fun i => ?_, by linarith, fun l => ?_, ?_, ⟨hm0, hx0⟩, ?_⟩⟩
  · fin_cases i
    · refine ⟨(tot_deg_le_of_mvpoly_poly_lem_252 ha hG.form).trans primeZmodDef_58,
        fun m => (coeff_le_of_mvpoly_poly_lem_6 hG.form hG.nonneg hG.size m).trans linear_recurrence_eq_lem_500, ?_⟩
      show MvPolynomial.eval _ (mvpolyPolyMvpolyDef_60 G) = 0
      rw [mvpoly_poly_eq_lem_2048]
      exact hy0
    · refine ⟨?_, fun m => (mvpoly_poly_coeff_le_lem_20 m₀ m).trans (by linarith), ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination hrel
  · fin_cases l
    · show logHeightFinrankDef_2 x ≤ 1 * _
      linarith
    · show logHeightFinrankDef_2 y ≤ (a : ℝ) * _
      linarith
    · show logHeightFinrankDef_2 z ≤ 1 * _
      linarith
    · show logHeightFinrankDef_2 u₁ ≤ 1 * _
      linarith
    · show logHeightFinrankDef_2 tensorLiouvilleDef_56 ≤ 1 * _
      linarith
  · show _ ≤ logNorm x
    linarith
  · have hΔ := mvpoly_poly_deriv_ne_zero_lem_36 (combinatorics_graph_prop_of_mvpoly_poly_lem_34 hG.form) (by exact_mod_cast hx0 : (x : F) ≠ 0) h1t
    have hz' : (x : F) * t = (z : F) := by rw [hz, mul_comm]
    rw [hz'] at hΔ
    exact hΔ

end Arithmetic2.AllDegreesForm
