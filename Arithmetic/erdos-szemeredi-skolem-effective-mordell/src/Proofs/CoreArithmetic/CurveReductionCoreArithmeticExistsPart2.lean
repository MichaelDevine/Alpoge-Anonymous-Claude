module
public import Proofs.MatrixLinear.CurveReductionSchemesCurvesMem

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField IsDedekindDomain AbcStatement Module

theorem core_arithmetic_exists_lem_70 {P : ℝ → Prop} {B : ℝ} (hB : 0 < B) (h₀ : ∃ J, P J)
    (h : ∀ J, P J → B ≤ J → P (J / 2)) : ∃ J ≤ B, P J := by
  obtain ⟨J₀, hJ₀⟩ := h₀
  have key : ∀ k : ℕ, (∃ J ≤ B, P J) ∨ P (J₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hJ₀)
    | succ k ih =>
      rcases ih with hex | hk
      · exact Or.inl hex
      rcases le_or_gt (J₀ / 2 ^ k) B with hle | hlt
      · exact Or.inl ⟨_, hle, hk⟩
      · right
        have := h _ hk hlt.le
        rwa [div_div, ← pow_succ] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (J₀ / B)
  rcases key k with hex | hP
  · exact hex
  refine ⟨_, ?_, hP⟩
  have h_le_hyp_2840 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hB] at hk
  nlinarith

theorem SchemesCurvesNs262.CoreArithmeticNs26.mono {g d : ℕ} {X : SchemesCurvesNs262 g d} {J J' : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K}
    (h : X.CoreArithmeticNs26 J e) (matrix_eq_zero_lem_168 : J ≤ J') : X.CoreArithmeticNs26 J' e :=
  ⟨⟨h.span_eq, h.val_fld_3600.mono matrix_eq_zero_lem_168⟩, h.prop_fld_2080⟩

theorem core_arithmetic_exists_lem_734 (g d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : SchemesCurvesNs262 g d) (B : ℝ), 0 ≤ B →
    X.CoreArithmeticNs76 B → ∃ e, X.CoreArithmeticNs26 (C * (B + X.size)) e := by
  obtain ⟨CoreArithmeticNs2082, val_fld_4704, hgen⟩ := discr_submodule_le_of_finrank_lin_indep_lem d
  obtain ⟨IsMatrixLinearEqPred1664, h_step_hyp_23234, hcomp⟩ := sum_le_lem_1466 (8 * g - 8) (7 * (g - 1))
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨IsMatrixLinearEqPred1664 * (2 * m + 8 + CoreArithmeticNs2082 + 1) + 1, by positivity, ?_⟩
  intro X B hB ⟨Λ, Λ', N, N', n', f, lam, f', h_step_hyp_60558, hf, hf', hloc, hΛ, hN, hmul, val_fld_4140, h_norm_lt_hyp_6⟩
  have h_exists_hyp_210 := witt_subspace_prop_of_inf_place_submodule_lem hB hf hf' hΛ hN hmul val_fld_4140 h_norm_lt_hyp_6
  obtain ⟨N₀, hN₀, h_step_hyp_25414, hidx⟩ := hf.index
  obtain ⟨P, hP, h_mem_hyp_2074, h_eq_hyp_8408⟩ :=
    hgen X.F X.K X.finrank_eq _ f Λ N₀ hf.linearIndependent hf.mem hN₀ hidx
  have hsize : 1 ≤ X.size := abelian_heights_le_of_prime_spectrum_lem_32 _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := discr_log_le_of_prime_spectrum_lem _
  have diff_on_diff_exists_lem_8 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_step_hyp_25414
  set B₁ := (2 * m + 8) * B + CoreArithmeticNs2082 * (B + X.size)
  have h_le_hyp_9908 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have h_step_hyp_1086 : ∀ i a, ht (P i a) ≤ B₁ := fun i a =>
    (hP i a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) val_fld_4704])
  have he := hcomp X.F X.K (Fin ((d + 1) * (7 * (g - 1)))) f P B₁ (by positivity)
    (h_exists_hyp_210.mono h_le_hyp_9908) h_step_hyp_1086
  refine ⟨fun i => ∑ a, P i a • f a, ⟨⟨h_eq_hyp_8408.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ (2 * m + 8 + CoreArithmeticNs2082 + 1) * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 8) (by linarith : (0 : ℝ) ≤ X.size)]
    calc IsMatrixLinearEqPred1664 * (B₁ + 1) ≤ IsMatrixLinearEqPred1664 * ((2 * m + 8 + CoreArithmeticNs2082 + 1) * (B + X.size)) := mul_le_mul_of_nonneg_left h1 h_step_hyp_23234
      _ ≤ _ := by nlinarith
  · obtain ⟨hle, h_step_hyp_32146⟩ := hloc l hl
    exact matrix_linear_eq_of_ideal_submodule_lem h_mem_hyp_2074 hle (fun c hc h hh => (X.place l hl).schemes_curves_mem_lem_38 hc hh) h_step_hyp_32146

theorem WittSubspaceNs10.core_arithmetic_exists_lem_66 (h : WittSubspaceNs10) {g d : ℕ} (hg : 2 ≤ g) : ∃ (c : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : SchemesCurvesNs262 g d, X.IsIdealLePred8 c → (∃ J e, X.CoreArithmeticNs26 J e) → ∃ e, X.CoreArithmeticNs26 (C * X.size) e := by
  obtain ⟨C₀, hC₀, h_step_hyp_48842⟩ := core_arithmetic_exists_lem_734 g d
  obtain ⟨c, ρ, hρ, hc⟩ := h g d hg (1 / (4 * C₀)) (by positivity)
  refine ⟨c, max (1 / ρ) (4 * C₀), by positivity, fun X hX ⟨J, e, he⟩ => ?_⟩
  have hsize : 1 ≤ X.size := abelian_heights_le_of_prime_spectrum_lem_32 _
  obtain ⟨J', hJ', e', matrix_linear_eq_zero_lem_1192⟩ := core_arithmetic_exists_lem_70 (P := fun J => ∃ e, X.CoreArithmeticNs26 J e)
    (B := max (1 / ρ) (4 * C₀) * X.size) (by positivity) ⟨J, e, he⟩ fun J ⟨e, he⟩ matrix_eq_zero_lem_168 => by
      have h1 : 1 / ρ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans matrix_eq_zero_lem_168
      have h2 : 4 * C₀ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans matrix_eq_zero_lem_168
      have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) h2
      have h_le_hyp_5314 : X.size ≤ ρ * J := by
        rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hρ] at h1
        linarith
      obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h_step_hyp_48842 X _ (by positivity) (hc X hX J e he h_le_hyp_5314)
      refine ⟨e', matrix_linear_eq_zero_lem_1192.mono ?_⟩
      have : C₀ * (1 / (4 * C₀) * J) = J / 4 := by field_simp
      nlinarith
  exact ⟨e', matrix_linear_eq_zero_lem_1192.mono hJ'⟩

end Arithmetic2.CurveReduction
