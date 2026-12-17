module

public import Proofs.Norm.ComplexNormFinset8
public import Proofs.Measure.MeasureComplexAnalyticNe
public import Proofs.Measure.MeasurableMeasureIntegrable72

@[expose] public section

namespace aux_sym_10207.AuxNs6808

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem norm_card_le_of_complex_lem_6 (θ e : G → ℂ) {b : ℝ} (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖aux_sym_4336 θ e‖ ≤ (∑ σ : G, ‖θ σ‖) * (Fintype.card G * b ^ 2) := by
  have h := norm_card_le_of_complex_lem_9 θ 0 e (a := 0) (fun τ => by simp) hb
  have hz : aux_sym_4336 θ 0 = 0 := by simp [aux_sym_4336]
  simpa [hz] using h

theorem norm_card_le_of_complex_lem_18 (θ A e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖A τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    (aux_sym_4336 θ (fun τ => A τ + e τ)).re ≤
      (aux_sym_4336 θ A).re + (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  have h := norm_card_le_of_complex_lem_9 θ A e ha hb
  have h2 := (le_abs_self _).trans
    (Complex.abs_re_le_norm (aux_sym_4336 θ (fun τ => A τ + e τ) - aux_sym_4336 θ A))
  rw [Complex.sub_re] at h2
  linarith

theorem complex_norm_le_lem_64 (D : AuxNs208 sh) (h0 : ∑ σ : G, D.aux_sym_153 0 σ = 0) {γ : ℝ}
    (hγ : ¬ complexSumDef_73 (D.aux_sym_153 γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ u0 T : ℝ, 0 < u0 → 0 ≤ T →
      ∑ t ∈ ({0, γ, -γ} : Finset ℝ),
          (aux_sym_4336 (D.aux_sym_153 t) (fun τ => integralComplexDef_11 T (target γ ψ u0 T τ) t)).re ≤
        -(κ * logDef_16 u0 T ^ 2) + C * (logDef_16 u0 T + 1) := by
  rcases eq_or_ne γ 0 with rfl | h_step_29846
  · have hθ : ∀ σ, starRingEnd ℂ (D.aux_sym_153 0 σ) = D.aux_sym_153 0 σ := fun σ => by
      have := aux_eq_lem_1237 D 0 σ
      rw [neg_zero] at this
      exact this.symm
    obtain ⟨x, hx1, hx⟩ := complex_le_lem_36 hθ hγ
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa [Complex.norm_real] using hx1 τ,
      -(aux_sym_4336 (D.aux_sym_153 0) (fun τ => (x τ : ℂ))).re, by linarith, 0, fun u0 T hu0 hT => ?_⟩
    have hS : ({0, 0, -0} : Finset ℝ) = {0} := by simp
    rw [hS, Finset.sum_singleton]
    have hF : (fun τ => integralComplexDef_11 T (target 0 (fun τ => (x τ : ℂ)) u0 T τ) 0) =
        fun τ => (logDef_16 u0 T : ℂ) + ((logDef_16 u0 T : ℝ) : ℂ) * (x τ : ℂ) := by
      funext τ
      rw [complex_eq_lem_568 _ _ hu0 hT]
      simp only [add_zero, sub_zero, aux_eq_lem_11385 hu0 hT, Complex.conj_ofReal]
      ring
    rw [hF, eq_of_complex_sum_lem_3 _ _ h0, complex_eq_lem_321, Complex.re_ofReal_mul]
    nlinarith
  · obtain ⟨φ, hφ1, hφ⟩ := complex_norm_le_lem_91 hγ
    have hg : 0 < |γ| := abs_pos.2 h_step_29846
    set n : ℝ := (Fintype.card G : ℝ) with hn
    set S0 : ℝ := ∑ σ : G, ‖D.aux_sym_153 0 σ‖ with hS0
    set S1 : ℝ := ∑ σ : G, ‖D.aux_sym_153 γ σ‖ with hS1
    set aux_sym_7370 : ℝ := ∑ σ : G, ‖D.aux_sym_153 (-γ) σ‖ with hS2
    set b : ℝ := 3 / |γ| with hb
    set aux_sym_3389 : ℝ := 2 / |γ| with aux_sym_989
    have aux_sym_1930 : 0 ≤ n := Nat.cast_nonneg _
    have h_step_54849 : 0 ≤ S0 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_step_36010 : 0 ≤ S1 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_step_14798 : 0 ≤ aux_sym_7370 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_step_16596 : 0 ≤ b := by positivity
    have h_step_29298 : 0 ≤ aux_sym_3389 := by positivity
    refine ⟨fun τ => starRingEnd ℂ (φ τ), fun τ => by simpa using hφ1 τ,
      -(aux_sym_4336 (D.aux_sym_153 γ) φ).re / 2, by linarith, S0 * (n * aux_sym_3389 ^ 2) + (S1 + aux_sym_7370) * (n * (b + b ^ 2)),
      fun u0 T hu0 hT => ?_⟩
    set B : ℝ := logDef_16 u0 T with hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (norm_le_lem_293 hu0 hT 0)
    have h_step_29025 : ∀ ξ : ℝ, ξ ≠ 0 → ‖complexDef_234 u0 T ξ‖ ≤ 2 / |ξ| := fun ξ hξ =>
      norm_le_lem_187 hu0 hT hξ
    have h_step_6520 : ∀ (τ : G) (ξ : ℝ), ξ ≠ 0 →
        ‖starRingEnd ℂ (φ τ) / 2 * complexDef_234 u0 T ξ‖ ≤ 1 / |ξ| ∧
          ‖φ τ / 2 * complexDef_234 u0 T ξ‖ ≤ 1 / |ξ| := by
      intro τ ξ hξ
      have h1 := h_step_29025 ξ hξ
      have h2 := hφ1 τ
      have h_step_26704 : 0 < |ξ| := abs_pos.2 hξ
      have key : ‖φ τ‖ / 2 * ‖complexDef_234 u0 T ξ‖ ≤ 1 / |ξ| := by
        calc ‖φ τ‖ / 2 * ‖complexDef_234 u0 T ξ‖ ≤ 1 / 2 * (2 / |ξ|) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
          _ = 1 / |ξ| := by ring
      refine ⟨?_, ?_⟩ <;> simpa [norm_mul, Complex.norm_conj] using key
    have h_step_54243 : |γ + γ| = 2 * |γ| := by rw [← two_mul, abs_mul, abs_two]
    have h_step_563 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    have h_step_41736 : 2 / |γ| + 1 / (2 * |γ|) ≤ b := by
      rw [hb, div_add_div _ _ hg.ne' (by positivity), div_le_div_iff₀ (by positivity) hg]
      nlinarith
    have hne1 : (0 : ℝ) ∉ ({γ, -γ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h_step_29846 h.symm, fun h => h_step_29846 (by linarith)⟩
    have hne2 : γ ∉ ({-γ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]
      intro h
      exact h_step_29846 (by linarith)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have e0 : (aux_sym_4336 (D.aux_sym_153 0) (fun τ => integralComplexDef_11 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0)).re ≤ S0 * (n * aux_sym_3389 ^ 2) := by
      have hF : (fun τ => integralComplexDef_11 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0) =
          fun τ => (B : ℂ) + (starRingEnd ℂ (φ τ) / 2 * complexDef_234 u0 T γ +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * complexDef_234 u0 T (-γ)) := by
        funext τ
        rw [complex_eq_lem_568 _ _ hu0 hT, aux_eq_lem_11385 hu0 hT, zero_add, zero_sub]
        ring
      rw [hF, eq_of_complex_sum_lem_3 _ _ h0]
      refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_card_le_of_complex_lem_6 _ _ ?_)
      intro τ
      rw [Complex.conj_conj]
      refine (norm_add_le _ _).trans ?_
      have h1 := (h_step_6520 τ γ h_step_29846).1
      have h2 := (h_step_6520 τ (-γ) (neg_ne_zero.2 h_step_29846)).2
      rw [abs_neg] at h2
      rw [aux_sym_989]
      linarith [show 1 / |γ| + 1 / |γ| = 2 / |γ| by ring]
    have e1 : (aux_sym_4336 (D.aux_sym_153 γ) (fun τ => integralComplexDef_11 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ)).re ≤
        (B / 2) ^ 2 * (aux_sym_4336 (D.aux_sym_153 γ) φ).re + S1 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => integralComplexDef_11 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ) =
          fun τ => ((B / 2 : ℝ) : ℂ) * φ τ + (complexDef_234 u0 T γ +
            starRingEnd ℂ (φ τ) / 2 * complexDef_234 u0 T (γ + γ)) := by
        funext τ
        rw [complex_eq_lem_568 _ _ hu0 hT, sub_self, aux_eq_lem_11385 hu0 hT, Complex.conj_conj]
        push_cast
        ring
      rw [hF]
      refine (norm_card_le_of_complex_lem_18 _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := h_step_29025 γ h_step_29846
        have h2 := (h_step_6520 τ (γ + γ) (by rw [← two_mul]; exact mul_ne_zero two_ne_zero h_step_29846)).1
        rw [h_step_54243] at h2
        linarith
      · rw [complex_eq_lem_321, Complex.re_ofReal_mul]
    have e2 : (aux_sym_4336 (D.aux_sym_153 (-γ)) (fun τ => integralComplexDef_11 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ))).re ≤
        (B / 2) ^ 2 * (aux_sym_4336 (D.aux_sym_153 γ) φ).re + aux_sym_7370 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => integralComplexDef_11 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ)) =
          fun τ => ((B / 2 : ℝ) : ℂ) * starRingEnd ℂ (φ τ) + (complexDef_234 u0 T (-γ) +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * complexDef_234 u0 T (-γ - γ)) := by
        funext τ
        rw [complex_eq_lem_568 _ _ hu0 hT, neg_add_cancel, aux_eq_lem_11385 hu0 hT]
        push_cast
        ring
      rw [hF]
      refine (norm_card_le_of_complex_lem_18 _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_conj]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := h_step_29025 (-γ) (neg_ne_zero.2 h_step_29846)
        rw [abs_neg] at h1
        have h2 := (h_step_6520 τ (-γ - γ) (by
          rw [show -γ - γ = -(2 * γ) by ring]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero h_step_29846))).2
        rw [Complex.conj_conj] at *
        rw [h_step_563] at h2
        linarith
      · have hθ : D.aux_sym_153 (-γ) = fun σ => starRingEnd ℂ (D.aux_sym_153 γ σ) := funext (aux_eq_lem_1237 D γ)
        have hc : (aux_sym_4336 (D.aux_sym_153 (-γ)) (fun τ => starRingEnd ℂ (φ τ))).re =
            (aux_sym_4336 (D.aux_sym_153 γ) φ).re := by
          rw [hθ, complex_lem_227, Complex.conj_re]
        rw [complex_eq_lem_321, Complex.re_ofReal_mul, hc]
    have h_step_16121 : 0 ≤ B * b := mul_nonneg hB0 h_step_16596
    have t1 : 0 ≤ S0 * (n * aux_sym_3389 ^ 2) * B := by positivity
    have t2 : 0 ≤ (S1 + aux_sym_7370) * (n * (b + b ^ 2 * B)) := by positivity
    nlinarith

end aux_sym_10207.AuxNs6808
