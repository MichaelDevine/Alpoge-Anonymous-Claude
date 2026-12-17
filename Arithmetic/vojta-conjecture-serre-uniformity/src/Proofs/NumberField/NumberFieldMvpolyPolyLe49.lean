import Proofs.General.AuxLemmas1228
import Proofs.NumberField.NumberFieldPlaceMvpolyLe66

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349 aux_sym_5167.D.AuxNs6790

private lemma aux_le_lem_9944 (a N : ℕ) : (64 : ℝ) * (a + N + 2) ≤ auxDef_10293 a N := by
  have h : 64 * (a + N + 2) ≤ auxDef_10293 a N := by
    unfold auxDef_10293
    have := Nat.le_self_pow (by norm_num : 8 ≠ 0) (a + N + 2)
    omega
  exact_mod_cast h

private lemma log_le_lem_828 {a N : ℕ} {Λ E h K : ℝ} (ha : 1 ≤ a) (hΛ : 0 ≤ Λ) (hE : 1 ≤ E)
    (hK : 64 * ((a : ℝ) + N + 2) ≤ K) :
    4 * E + 2 ≤ K * (Λ + E) ∧ (N : ℝ) + Λ ≤ K * (Λ + E) ∧ Real.log 2 ≤ K * (Λ + E) ∧
      (N : ℝ) + a * N + Λ + a * (h + 2 * E + 1) ≤ a * (h + K * (Λ + E)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_44410 : 64 ≤ K := by linarith
  have hKN : 2 * (N : ℝ) + 3 ≤ K := by linarith
  have h_step_4225 : 64 * E ≤ K * E := mul_le_mul_of_nonneg_right h_step_44410 (by linarith)
  have h_step_416 : Λ ≤ K * Λ := le_mul_of_one_le_left hΛ (by linarith)
  have hK1 : K ≤ K * E := le_mul_of_one_le_right (by linarith) hE
  have aux_sym_8615 : K * (Λ + E) = K * Λ + K * E := by ring
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have s1 : (a : ℝ) * (2 * N + 3) * E ≤ a * K * E := by
    have := mul_le_mul_of_nonneg_left hKN (by linarith : (0 : ℝ) ≤ a)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have s2 : Λ ≤ a * K * Λ := le_mul_of_one_le_left hΛ (by nlinarith)
  have aux_sym_7098 : (N : ℝ) ≤ a * N := le_mul_of_one_le_left aux_sym_6804 ha'
  have aux_sym_9858 : (a : ℝ) * N ≤ a * N * E := le_mul_of_one_le_right (by positivity) hE
  have aux_sym_4813 : (a : ℝ) ≤ a * E := le_mul_of_one_le_right (by linarith) hE
  have e1 : (a : ℝ) * (h + K * (Λ + E)) = a * h + a * K * Λ + a * K * E := by ring
  have e2 : (a : ℝ) * (2 * N + 3) * E = 2 * (a * N * E) + 2 * (a * E) + a * E := by ring
  rw [e1]
  linarith

theorem aux_lem_27334 : aux_decl_720 auxDef_10293 := by
  intro a N F _ _ G s t Λ ha hN hG h1t aux_sym_2202 aux_sym_4050
  obtain ⟨x, z, hx0, hz, hxw, hnx, hI⟩ := place_finrank_ne_zero_lem_6 t aux_sym_4050
  obtain ⟨m₀, u₁, aux_sym_2424, hm0, hrel, h_step_53620⟩ := place_ne_zero_of_finrank_ideal_lem x z hx0 hI
  have aux_sym_8602 : 0 ≤ aux_sym_4157.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have aux_sym_4735 : 1 ≤ aux_sym_7889 F := aux_le_lem_6563
  obtain ⟨h_step_13788, h_step_26775, hlm, h_step_28785, h_step_29492⟩ := le_of_place_exp_lem_4 t aux_sym_4050 aux_le_lem_6995 aux_sym_8602 aux_sym_4735 exp_le_lem_241
    x z m₀ u₁ aux_sym_2424 hz hxw h_step_53620 hrel
  have hM : (1 : ℝ) ≤ Real.exp (aux_sym_4157.ht t + 2 * aux_sym_7889 F + 1) := Real.one_le_exp (by linarith)
  have h_step_42628 : house (x : F) ≤ Real.exp (aux_sym_4157.ht t + 2 * aux_sym_7889 F + 1) :=
    (exp_le_lem_274 x).trans (Real.exp_le_exp.2 (by linarith))
  have h_step_52167 : house (z : F) ≤ Real.exp (aux_sym_4157.ht t + 2 * aux_sym_7889 F + 1) :=
    (exp_le_lem_274 z).trans (Real.exp_le_exp.2 h_step_26775)
  obtain ⟨y, -, hy0, hyh⟩ := mvpoly_exp_eq_zero_of_number_field_lem hG.form (by omega) hG.size aux_sym_2202 x z hz hM h_step_42628 h_step_52167
  have h_step_18595 := le_of_exp_lem_35 y hG.nonneg (by linarith) hyh
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := log_le_lem_828 (h := aux_sym_4157.ht t) ha hG.nonneg aux_sym_4735 (aux_le_lem_9944 a N)
  have aux_sym_10693 : a * N ≤ aux_sym_1615 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ aux_decl_457 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (aux_decl_457 a N)]
  have aux_sym_969 : 2 ≤ aux_sym_1615 a N := by
    have : 2 ≤ a * N := by nlinarith
    omega
  refine ⟨m₀, ![x, y, z, u₁, aux_sym_2424], ⟨fun i => ?_, by linarith, fun l => ?_, ?_, ⟨hm0, hx0⟩, ?_⟩⟩
  · fin_cases i
    · refine ⟨(mvpoly_le_lem_230 ha hG.form).trans aux_sym_10693,
        fun m => (coeff_le_of_mvpoly_lem_6 hG.form hG.nonneg hG.size m).trans aux_sym_5555, ?_⟩
      show MvPolynomial.eval _ (auxDef_1973 G) = 0
      rw [mvpoly_eval_eq_lem_36]
      exact hy0
    · refine ⟨?_, fun m => (mvpoly_coeff_le_lem_4 m₀ m).trans (by linarith), ?_⟩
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
    · show aux_sym_2211 x ≤ 1 * _
      linarith
    · show aux_sym_2211 y ≤ (a : ℝ) * _
      linarith
    · show aux_sym_2211 z ≤ 1 * _
      linarith
    · show aux_sym_2211 u₁ ≤ 1 * _
      linarith
    · show aux_sym_2211 aux_sym_2424 ≤ 1 * _
      linarith
  · show _ ≤ aux_sym_4393 x
    linarith
  · have hΔ := mvpoly_eval_ne_zero_lem_14 (of_mvpoly_lem_80 hG.form) (by exact_mod_cast hx0 : (x : F) ≠ 0) h1t
    have hz' : (x : F) * t = (z : F) := by rw [hz, mul_comm]
    rw [hz'] at hΔ
    exact hΔ

end aux_sym_5167.aux_sym_10058
