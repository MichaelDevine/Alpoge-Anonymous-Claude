module

public import Proofs.CombinatoricsGraph.ConvexMeasureNs2208Sum264
public import Proofs.ComplexAnalytic.ComplexAnalyticNs204AnalyticOrderTendsto
public import Proofs.ConvexMeasure.ConvexMeasureNs2208Norm8

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs2208

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem card_norm_sum_le_lem_2 (θ e : G → ℂ) {b : ℝ} (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖sumDef_264 θ e‖ ≤ (∑ σ : G, ‖θ σ‖) * (Fintype.card G * b ^ 2) := by
  have h := card_norm_sum_le_lem_4 θ 0 e (a := 0) (fun τ => by simp) hb
  have hz : sumDef_264 θ 0 = 0 := by simp [sumDef_264]
  simpa [hz] using h

theorem card_norm_sum_le_lem_6 (θ A e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖A τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    (sumDef_264 θ (fun τ => A τ + e τ)).re ≤
      (sumDef_264 θ A).re + (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  have h := card_norm_sum_le_lem_4 θ A e ha hb
  have h2 := (le_abs_self _).trans
    (Complex.abs_re_le_norm (sumDef_264 θ (fun τ => A τ + e τ) - sumDef_264 θ A))
  rw [Complex.sub_re] at h2
  linarith

theorem sum_le_of_norm_lem (D : ConvexMeasureNs50 sh) (h0 : ∑ σ : G, D.matrixLinearDef_20 0 σ = 0) {γ : ℝ}
    (hγ : ¬ IsSumLePred104 (D.matrixLinearDef_20 γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ u0 T : ℝ, 0 < u0 → 0 ≤ T →
      ∑ t ∈ ({0, γ, -γ} : Finset ℝ),
          (sumDef_264 (D.matrixLinearDef_20 t) (fun τ => integralDef_42 T (target γ ψ u0 T τ) t)).re ≤
        -(κ * logDef_12 u0 T ^ 2) + C * (logDef_12 u0 T + 1) := by
  rcases eq_or_ne γ 0 with rfl | h_le_hyp_8336
  · have hθ : ∀ σ, starRingEnd ℂ (D.matrixLinearDef_20 0 σ) = D.matrixLinearDef_20 0 σ := fun σ => by
      have := supp_mem_lem_8 D 0 σ
      rw [neg_zero] at this
      exact this.symm
    obtain ⟨x, hx1, hx⟩ := abs_le_lem_1586 hθ hγ
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa [Complex.norm_real] using hx1 τ,
      -(sumDef_264 (D.matrixLinearDef_20 0) (fun τ => (x τ : ℂ))).re, by linarith, 0, fun u0 T hu0 hT => ?_⟩
    have hS : ({0, 0, -0} : Finset ℝ) = {0} := by simp
    rw [hS, Finset.sum_singleton]
    have hF : (fun τ => integralDef_42 T (target 0 (fun τ => (x τ : ℂ)) u0 T τ) 0) =
        fun τ => (logDef_12 u0 T : ℂ) + ((logDef_12 u0 T : ℝ) : ℂ) * (x τ : ℂ) := by
      funext τ
      rw [convex_measure_eq_lem_5694 _ _ hu0 hT]
      simp only [add_zero, sub_zero, convex_measure_eq_lem_5162 hu0 hT, Complex.conj_ofReal]
      ring
    rw [hF, combinatorics_graph_eq_of_sum_lem_62 _ _ h0, combinatorics_graph_eq_lem_2492, Complex.re_ofReal_mul]
    nlinarith
  · obtain ⟨φ, hφ1, hφ⟩ := norm_le_lem_726 hγ
    have hg : 0 < |γ| := abs_pos.2 h_le_hyp_8336
    set n : ℝ := (Fintype.card G : ℝ) with hn
    set S0 : ℝ := ∑ σ : G, ‖D.matrixLinearDef_20 0 σ‖ with hS0
    set S1 : ℝ := ∑ σ : G, ‖D.matrixLinearDef_20 γ σ‖ with hS1
    set CoreArithmeticNs2740 : ℝ := ∑ σ : G, ‖D.matrixLinearDef_20 (-γ) σ‖ with hS2
    set b : ℝ := 3 / |γ| with hb
    set matrix_linear_eq_lem_4104 : ℝ := 2 / |γ| with polynomial_rings_eq_lem_496
    have core_arithmetic_le_lem_1142 : 0 ≤ n := Nat.cast_nonneg _
    have h_le_hyp_15096 : 0 ≤ S0 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_le_hyp_10120 : 0 ≤ S1 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_le_hyp_4048 : 0 ≤ CoreArithmeticNs2740 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_le_hyp_4566 : 0 ≤ b := by positivity
    have h_coeff_ne_zero_hyp_20 : 0 ≤ matrix_linear_eq_lem_4104 := by positivity
    refine ⟨fun τ => starRingEnd ℂ (φ τ), fun τ => by simpa using hφ1 τ,
      -(sumDef_264 (D.matrixLinearDef_20 γ) φ).re / 2, by linarith, S0 * (n * matrix_linear_eq_lem_4104 ^ 2) + (S1 + CoreArithmeticNs2740) * (n * (b + b ^ 2)),
      fun u0 T hu0 hT => ?_⟩
    set B : ℝ := logDef_12 u0 T with hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (norm_le_lem_1100 hu0 hT 0)
    have h_tendsto_hyp_68 : ∀ ξ : ℝ, ξ ≠ 0 → ‖normDef_8 u0 T ξ‖ ≤ 2 / |ξ| := fun ξ hξ =>
      norm_abs_le_lem_104 hu0 hT hξ
    have h_le_hyp_1738 : ∀ (τ : G) (ξ : ℝ), ξ ≠ 0 →
        ‖starRingEnd ℂ (φ τ) / 2 * normDef_8 u0 T ξ‖ ≤ 1 / |ξ| ∧
          ‖φ τ / 2 * normDef_8 u0 T ξ‖ ≤ 1 / |ξ| := by
      intro τ ξ hξ
      have h1 := h_tendsto_hyp_68 ξ hξ
      have h2 := hφ1 τ
      have h_step_hyp_30254 : 0 < |ξ| := abs_pos.2 hξ
      have key : ‖φ τ‖ / 2 * ‖normDef_8 u0 T ξ‖ ≤ 1 / |ξ| := by
        calc ‖φ τ‖ / 2 * ‖normDef_8 u0 T ξ‖ ≤ 1 / 2 * (2 / |ξ|) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
          _ = 1 / |ξ| := by ring
      refine ⟨?_, ?_⟩ <;> simpa [norm_mul, Complex.norm_conj] using key
    have h_abs_hyp_164 : |γ + γ| = 2 * |γ| := by rw [← two_mul, abs_mul, abs_two]
    have h_abs_hyp : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    have h_step_hyp_47216 : 2 / |γ| + 1 / (2 * |γ|) ≤ b := by
      rw [hb, div_add_div _ _ hg.ne' (by positivity), div_le_div_iff₀ (by positivity) hg]
      nlinarith
    have hne1 : (0 : ℝ) ∉ ({γ, -γ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h_le_hyp_8336 h.symm, fun h => h_le_hyp_8336 (by linarith)⟩
    have hne2 : γ ∉ ({-γ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]
      intro h
      exact h_le_hyp_8336 (by linarith)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have e0 : (sumDef_264 (D.matrixLinearDef_20 0) (fun τ => integralDef_42 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0)).re ≤ S0 * (n * matrix_linear_eq_lem_4104 ^ 2) := by
      have hF : (fun τ => integralDef_42 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0) =
          fun τ => (B : ℂ) + (starRingEnd ℂ (φ τ) / 2 * normDef_8 u0 T γ +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * normDef_8 u0 T (-γ)) := by
        funext τ
        rw [convex_measure_eq_lem_5694 _ _ hu0 hT, convex_measure_eq_lem_5162 hu0 hT, zero_add, zero_sub]
        ring
      rw [hF, combinatorics_graph_eq_of_sum_lem_62 _ _ h0]
      refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (card_norm_sum_le_lem_2 _ _ ?_)
      intro τ
      rw [Complex.conj_conj]
      refine (norm_add_le _ _).trans ?_
      have h1 := (h_le_hyp_1738 τ γ h_le_hyp_8336).1
      have h2 := (h_le_hyp_1738 τ (-γ) (neg_ne_zero.2 h_le_hyp_8336)).2
      rw [abs_neg] at h2
      rw [polynomial_rings_eq_lem_496]
      linarith [show 1 / |γ| + 1 / |γ| = 2 / |γ| by ring]
    have e1 : (sumDef_264 (D.matrixLinearDef_20 γ) (fun τ => integralDef_42 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ)).re ≤
        (B / 2) ^ 2 * (sumDef_264 (D.matrixLinearDef_20 γ) φ).re + S1 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => integralDef_42 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ) =
          fun τ => ((B / 2 : ℝ) : ℂ) * φ τ + (normDef_8 u0 T γ +
            starRingEnd ℂ (φ τ) / 2 * normDef_8 u0 T (γ + γ)) := by
        funext τ
        rw [convex_measure_eq_lem_5694 _ _ hu0 hT, sub_self, convex_measure_eq_lem_5162 hu0 hT, Complex.conj_conj]
        push_cast
        ring
      rw [hF]
      refine (card_norm_sum_le_lem_6 _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := h_tendsto_hyp_68 γ h_le_hyp_8336
        have h2 := (h_le_hyp_1738 τ (γ + γ) (by rw [← two_mul]; exact mul_ne_zero two_ne_zero h_le_hyp_8336)).1
        rw [h_abs_hyp_164] at h2
        linarith
      · rw [combinatorics_graph_eq_lem_2492, Complex.re_ofReal_mul]
    have e2 : (sumDef_264 (D.matrixLinearDef_20 (-γ)) (fun τ => integralDef_42 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ))).re ≤
        (B / 2) ^ 2 * (sumDef_264 (D.matrixLinearDef_20 γ) φ).re + CoreArithmeticNs2740 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => integralDef_42 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ)) =
          fun τ => ((B / 2 : ℝ) : ℂ) * starRingEnd ℂ (φ τ) + (normDef_8 u0 T (-γ) +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * normDef_8 u0 T (-γ - γ)) := by
        funext τ
        rw [convex_measure_eq_lem_5694 _ _ hu0 hT, neg_add_cancel, convex_measure_eq_lem_5162 hu0 hT]
        push_cast
        ring
      rw [hF]
      refine (card_norm_sum_le_lem_6 _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_conj]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := h_tendsto_hyp_68 (-γ) (neg_ne_zero.2 h_le_hyp_8336)
        rw [abs_neg] at h1
        have h2 := (h_le_hyp_1738 τ (-γ - γ) (by
          rw [show -γ - γ = -(2 * γ) by ring]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero h_le_hyp_8336))).2
        rw [Complex.conj_conj] at *
        rw [h_abs_hyp] at h2
        linarith
      · have hθ : D.matrixLinearDef_20 (-γ) = fun σ => starRingEnd ℂ (D.matrixLinearDef_20 γ σ) := funext (supp_mem_lem_8 D γ)
        have hc : (sumDef_264 (D.matrixLinearDef_20 (-γ)) (fun τ => starRingEnd ℂ (φ τ))).re =
            (sumDef_264 (D.matrixLinearDef_20 γ) φ).re := by
          rw [hθ, combinatorics_graph_eq_lem_3824, Complex.conj_re]
        rw [combinatorics_graph_eq_lem_2492, Complex.re_ofReal_mul, hc]
    have h_step_hyp_18248 : 0 ≤ B * b := mul_nonneg hB0 h_le_hyp_4566
    have t1 : 0 ≤ S0 * (n * matrix_linear_eq_lem_4104 ^ 2) * B := by positivity
    have t2 : 0 ≤ (S1 + CoreArithmeticNs2740) * (n * (b + b ^ 2 * B)) := by positivity
    nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs2208
