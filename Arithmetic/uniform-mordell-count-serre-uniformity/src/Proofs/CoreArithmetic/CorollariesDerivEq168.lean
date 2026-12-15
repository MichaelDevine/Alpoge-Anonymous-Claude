module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic794

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

private lemma deriv_eq_lem_168 {f g : ℂ → ℂ} {z : ℂ} (hg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w)
    (hf : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w)) :
    deriv (f ∘ g) z = deriv f (g z) * deriv g z ∧
    deriv (deriv (f ∘ g)) z =
      deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z ∧
    deriv (deriv (deriv (f ∘ g))) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
  have hfg := hg.and hf
  have h1 : deriv (f ∘ g) =ᶠ[𝓝 z] fun w ↦ deriv f (g w) * deriv g w := by
    filter_upwards [hfg] with w hw
    exact deriv_comp w hw.2.differentiableAt hw.1.differentiableAt
  have h2 : deriv (fun w ↦ deriv f (g w) * deriv g w) =ᶠ[𝓝 z] fun w ↦
      deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w := by
    filter_upwards [hfg] with w hw
    have e1 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g w) * deriv g w) w :=
      hw.2.deriv.differentiableAt.hasDerivAt.comp w hw.1.differentiableAt.hasDerivAt
    have e2 : HasDerivAt (deriv g) (deriv (deriv g) w) w := hw.1.deriv.differentiableAt.hasDerivAt
    have matrix_linear_eq_lem_9940 : HasDerivAt (fun w ↦ deriv f (g w) * deriv g w)
        (deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w) w := by
      convert e1.mul e2 using 1
      ring
    exact matrix_linear_eq_lem_9940.deriv
  have h3 : deriv (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
      deriv f (g w) * deriv (deriv g) w) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
    obtain ⟨h_ne_zero_hyp_186, hfz⟩ := hfg.self_of_nhds
    have a1 : HasDerivAt (fun w ↦ deriv (deriv f) (g w))
        (deriv (deriv (deriv f)) (g z) * deriv g z) z :=
      hfz.deriv.deriv.differentiableAt.hasDerivAt.comp z h_ne_zero_hyp_186.differentiableAt.hasDerivAt
    have a2 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g z) * deriv g z) z :=
      hfz.deriv.differentiableAt.hasDerivAt.comp z h_ne_zero_hyp_186.differentiableAt.hasDerivAt
    have a3 : HasDerivAt (deriv g) (deriv (deriv g) z) z := h_ne_zero_hyp_186.deriv.differentiableAt.hasDerivAt
    have polynomial_rings_le_lem_1128 : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) z) z :=
      h_ne_zero_hyp_186.deriv.deriv.differentiableAt.hasDerivAt
    have polynomial_rings_le_lem_1056 : HasDerivAt (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
        deriv f (g w) * deriv (deriv g) w)
        (deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
          3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
          deriv f (g z) * deriv (deriv (deriv g)) z) z := by
      convert (a1.mul (a3.pow 2)).add (a2.mul polynomial_rings_le_lem_1128) using 1
      simp only [Pi.pow_apply]
      push_cast
      ring
    exact polynomial_rings_le_lem_1056.deriv
  exact ⟨h1.eq_of_nhds, h1.deriv_eq.trans h2.eq_of_nhds, (h1.deriv.trans h2).deriv_eq.trans h3⟩

private lemma deriv_eq_zero_lem_124 {a b c d : ℤ} {z : ℂ} (hz : (c : ℂ) * z + d ≠ 0) :
    2 * deriv (polynomialRingsDef_410 a b c d) z * deriv (deriv (deriv (polynomialRingsDef_410 a b c d))) z -
      3 * deriv (deriv (polynomialRingsDef_410 a b c d)) z ^ 2 = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = (a : ℂ) * d - b * c := ⟨_, rfl⟩
  have ev : ∀ᶠ w in 𝓝 z, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) z).eventually_ne hz
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w + d) c w := fun w ↦ by
    simpa using ((hasDerivAt_id' w).const_mul (c : ℂ)).add_const (d : ℂ)
  have h1 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (polynomialRingsDef_410 a b c d) (δ / ((c : ℂ) * w + d) ^ 2) w := fun w hw ↦ by
    have ha : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w + b) a w := by
      simpa using ((hasDerivAt_id' w).const_mul (a : ℂ)).add_const (b : ℂ)
    have := ha.div (hl w) hw
    convert this using 1
    · funext τ
      rfl
    · rw [hδ]
      ring
  have h2 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2)
        (-2 * c * δ / ((c : ℂ) * w + d) ^ 3) w := fun w hw ↦ by
    have := (hasDerivAt_const w δ).div ((hl w).pow 2) (pow_ne_zero 2 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h3 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3)
        (6 * c ^ 2 * δ / ((c : ℂ) * w + d) ^ 4) w := fun w hw ↦ by
    have := (hasDerivAt_const w (-2 * c * δ)).div ((hl w).pow 3) (pow_ne_zero 3 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have CoreArithmeticNs3744 : deriv (polynomialRingsDef_410 a b c d) =ᶠ[𝓝 z] fun w ↦ δ / ((c : ℂ) * w + d) ^ 2 := by
    filter_upwards [ev] with w hw using (h1 w hw).deriv
  have E2 : deriv (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2) =ᶠ[𝓝 z]
      fun w ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3 := by
    filter_upwards [ev] with w hw using (h2 w hw).deriv
  rw [CoreArithmeticNs3744.eq_of_nhds, CoreArithmeticNs3744.deriv_eq, (h2 z hz).deriv, (CoreArithmeticNs3744.deriv.trans E2).deriv_eq, (h3 z hz).deriv]
  field_simp
  ring

private lemma core_arithmetic_eq_lem_23518 (a b c d : ℤ) (z : ℂ) :
    (polynomialRingsDef_410 a b c d z).im = ((a : ℝ) * d - b * c) * z.im / Complex.normSq (c * z + d) := by
  simp only [polynomialRingsDef_410, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma core_arithmetic_prop_lem_644 {x y d1 d2 d3 e1 e2 matrix_linear_eq_lem_9940 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 p1 p2 core_arithmetic_ne_zero_lem_70 : ℂ}
    (r1 : p1 * d1 = e1 * m1) (r2 : p2 * d1 ^ 2 + p1 * d2 = e2 * m1 ^ 2 + e1 * log_sum_prod_exists_lem)
    (matrix_linear_le_lem_238 : core_arithmetic_ne_zero_lem_70 * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3 =
      matrix_linear_eq_lem_9940 * m1 ^ 3 + 3 * e2 * m1 * log_sum_prod_exists_lem + e1 * abelian_heights_eq_lem_2914)
    (s1 : (2 * d1 * d3 - 3 * d2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2) +
      d1 ^ 4 * (x ^ 2 - 1968 * x + 2654208) = 0)
    (s2 : (2 * e1 * matrix_linear_eq_lem_9940 - 3 * e2 ^ 2) * (y ^ 2 * (y - 1728) ^ 2) +
      e1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) = 0)
    (coreArithmeticDef_2492 : 2 * m1 * abelian_heights_eq_lem_2914 - 3 * log_sum_prod_exists_lem ^ 2 = 0) (hd : d1 ≠ 0) :
    (2 * p1 * core_arithmetic_ne_zero_lem_70 - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) = 0 := by
  have key : ((2 * p1 * core_arithmetic_ne_zero_lem_70 - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) * d1 ^ 4 = 0 := by
    linear_combination (m1 ^ 4 * (x ^ 2 * (x - 1728) ^ 2)) * s2 +
      (e1 ^ 2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2)) * coreArithmeticDef_2492 -
      (p1 ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * s1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
          (core_arithmetic_ne_zero_lem_70 * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3) +
        (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) *
          ((p1 * d1) ^ 3 + (p1 * d1) ^ 2 * (e1 * m1) + (p1 * d1) * (e1 * m1) ^ 2 +
            (e1 * m1) ^ 3)) * r1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) * (e1 * m1)) * matrix_linear_le_lem_238 -
      (3 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
        ((p2 * d1 ^ 2 + p1 * d2) + (e2 * m1 ^ 2 + e1 * log_sum_prod_exists_lem))) * r2
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 4 hd)

theorem core_arithmetic_eventually_lem_102 {j₀ : ℂ} {ψ : ℂ → ℂ} {τ₀ : ℂ} {a b c d : ℤ}
    (h_step_hyp_15398 : 0 < τ₀.im) (diff_det_eq_of_matrix_lem_6 : 0 < a * d - b * c) (hj : polynomialRingsDef_838 τ₀ = j₀)
    (hψ : AnalyticAt ℂ ψ 0)
    (hrel : ∀ᶠ τ in 𝓝 τ₀, polynomialRingsDef_838 (polynomialRingsDef_410 a b c d τ) = j₀ + ψ (polynomialRingsDef_838 τ - j₀))
    (hnc : ∀ᶠ τ in 𝓝[≠] τ₀, polynomialRingsDef_838 τ ≠ j₀) :
    ∀ᶠ s in 𝓝 0, derivDef_86 j₀ ψ s = 0 := by
  have h_step_hyp_19300 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_re, Complex.mul_re, Complex.zero_im, Complex.zero_re] at core_arithmetic_eq_of_has_deriv_lem core_arithmetic_eq_of_has_deriv_lem_2
    have hc : (c : ℝ) = 0 := by
      have : (c : ℝ) * τ₀.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h_step_hyp_15398.ne'
    have hd : (d : ℝ) = 0 := by rw [hc] at core_arithmetic_eq_of_has_deriv_lem_2; linarith
    have hc' : c = 0 := by exact_mod_cast hc
    have hd' : d = 0 := by exact_mod_cast hd
    simp [hc', hd'] at diff_det_eq_of_matrix_lem_6
  have h_lt_hyp_438 : 0 < (polynomialRingsDef_410 a b c d τ₀).im := by
    rw [core_arithmetic_eq_lem_23518]
    have hdet' : (0 : ℝ) < (a : ℝ) * d - b * c := by exact_mod_cast diff_det_eq_of_matrix_lem_6
    exact div_pos (mul_pos hdet' h_step_hyp_15398) (Complex.normSq_pos.mpr hcd)
  have h_step_hyp_62242 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 → AnalyticAt ℂ (polynomialRingsDef_410 a b c d) w := fun w hw ↦ by
    unfold polynomialRingsDef_410
    exact (by fun_prop : AnalyticAt ℂ (fun τ : ℂ ↦ (a : ℂ) * τ + b) w).div (by fun_prop) hw
  have h_cont_hyp_178 : ContinuousAt (polynomialRingsDef_410 a b c d) τ₀ := (h_step_hyp_62242 τ₀ hcd).continuousAt
  have val_fld_2826 : ∀ᶠ w in 𝓝 τ₀, 0 < w.im := h_step_hyp_19300.mem_nhds h_step_hyp_15398
  have val_fld_1674 : ∀ᶠ w in 𝓝 τ₀, 0 < (polynomialRingsDef_410 a b c d w).im := h_cont_hyp_178.eventually (h_step_hyp_19300.mem_nhds h_lt_hyp_438)
  have val_fld_2138 : ∀ᶠ w in 𝓝 τ₀, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) τ₀).eventually_ne hcd
  have h_eq_hyp_3434 := diff_on_diff_eq_lem_34 h_step_hyp_15398
  have h_tendsto_hyp_26 : Tendsto (fun w ↦ polynomialRingsDef_838 w - j₀) (𝓝 τ₀) (𝓝 0) := by
    have : ContinuousAt (fun w ↦ polynomialRingsDef_838 w - j₀) τ₀ :=
      h_eq_hyp_3434.continuousAt.sub continuousAt_const
    simpa [hj] using this.tendsto
  have val_fld_2596 : ∀ᶠ w in 𝓝 τ₀, AnalyticAt ℂ ψ (polynomialRingsDef_838 w - j₀) :=
    h_tendsto_hyp_26.eventually hψ.eventually_analyticAt
  have core_arithmetic_eq_lem_3242 : ∀ᶠ w in 𝓝[≠] τ₀, deriv polynomialRingsDef_838 w ≠ 0 := by
    rcases h_eq_hyp_3434.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and val_fld_2826)
      have hconst : ∀ x ∈ Metric.ball τ₀ ε, polynomialRingsDef_838 x = j₀ := fun x hx ↦ by
        rw [← hj]
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ₀ ε).isPreconnected
          (fun w hw ↦ (diff_on_diff_eq_lem_34 (hball w hw).2).differentiableAt
            |>.differentiableWithinAt) (fun w hw ↦ (hball w hw).1) hx (Metric.mem_ball_self hε)
      obtain ⟨x, hx1, hx2⟩ :=
        (hnc.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hε))).exists
      exact hx1 (hconst x hx2)
    · exact h
  have h_eq_hyp_1326 : ∀ᶠ τ in 𝓝[≠] τ₀, derivDef_86 j₀ ψ (polynomialRingsDef_838 τ - j₀) = 0 := by
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := (val_fld_2826.and (val_fld_1674.and (val_fld_2138.and (val_fld_2596.and hrel)))).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds matrix_linear_eq_of_mvpoly_poly_lem_12, core_arithmetic_eq_lem_3242] with τ hτ hd
    obtain ⟨h_step_hyp_52704, h_le_hyp_1274, h_step_hyp_32778, -, h_eq_hyp_590⟩ := hτ.self_of_nhds
    have hgs : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (fun w ↦ polynomialRingsDef_838 w - j₀) w :=
      hτ.mono fun w hw ↦ (diff_on_diff_eq_lem_34 hw.1).sub analyticAt_const
    have matrix_eq_lem_1888 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ ψ ((fun w ↦ polynomialRingsDef_838 w - j₀) w) :=
      hτ.mono fun w hw ↦ hw.2.2.2.1
    have h_le_hyp_15442 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (polynomialRingsDef_410 a b c d) w :=
      hτ.mono fun w hw ↦ h_step_hyp_62242 w hw.2.2.1
    have hfM : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ polynomialRingsDef_838 (polynomialRingsDef_410 a b c d w) :=
      hτ.mono fun w hw ↦ diff_on_diff_eq_lem_34 hw.2.1
    obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := deriv_eq_lem_168 hgs matrix_eq_lem_1888
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := deriv_eq_lem_168 h_le_hyp_15442 hfM
    have artin_galois_eq_lem_3870 : deriv (fun w ↦ polynomialRingsDef_838 w - j₀) = deriv polynomialRingsDef_838 :=
      funext fun x ↦ deriv_sub_const j₀
    have hD : deriv (fun w ↦ (polynomialRingsDef_838 ∘ polynomialRingsDef_410 a b c d) w - j₀) =
        deriv (polynomialRingsDef_838 ∘ polynomialRingsDef_410 a b c d) := funext fun x ↦ deriv_sub_const j₀
    have hE : (ψ ∘ fun w ↦ polynomialRingsDef_838 w - j₀) =ᶠ[𝓝 τ]
        fun w ↦ (polynomialRingsDef_838 ∘ polynomialRingsDef_410 a b c d) w - j₀ :=
      hτ.mono fun w hw ↦ by
        simp only [Function.comp_apply, hw.2.2.2.2]
        ring
    have witt_subspace_eq_lem_336 := hE.deriv_eq
    have core_arithmetic_exists_lem_182 := hE.deriv.deriv_eq
    have matrix_linear_ne_zero_lem_334 := hE.deriv.deriv.deriv_eq
    rw [hD] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
    rw [artin_galois_eq_lem_3870] at c1 c2 matrix_linear_eq_lem_12938
    have hx : j₀ + (polynomialRingsDef_838 τ - j₀) = polynomialRingsDef_838 τ := by ring
    have S1 := deriv_eq_zero_lem_106 h_step_hyp_52704
    have CoreArithmeticNs2740 := deriv_eq_zero_lem_106 h_le_hyp_1274
    have coreArithmeticDef_2492 := deriv_eq_zero_lem_124 (a := a) (b := b) h_step_hyp_32778
    unfold derivDef_86
    rw [hx, ← h_eq_hyp_590]
    exact core_arithmetic_prop_lem_644 (c1.symm.trans (witt_subspace_eq_lem_336.trans linear_recurrence_eq_lem_486)) (c2.symm.trans (core_arithmetic_exists_lem_182.trans linear_recurrence_eq_lem_500))
      (matrix_linear_eq_lem_12938.symm.trans (matrix_linear_ne_zero_lem_334.trans linear_recurrence_eq_lem_320)) S1 CoreArithmeticNs2740 coreArithmeticDef_2492 hd
  have han : AnalyticAt ℂ (derivDef_86 j₀ ψ) 0 := by
    have h1 := hψ.deriv
    have h2 := h1.deriv
    have h3 := h2.deriv
    unfold derivDef_86
    fun_prop
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · exfalso
    have ht : Tendsto (fun w ↦ polynomialRingsDef_838 w - j₀) (𝓝[≠] τ₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h_tendsto_hyp_26.mono_left nhdsWithin_le_nhds)
        (hnc.mono fun w hw ↦ sub_ne_zero.mpr hw)
    obtain ⟨τ, h1, h2⟩ := ((ht.eventually h).and h_eq_hyp_1326).exists
    exact h1 h2

end Corollaries
