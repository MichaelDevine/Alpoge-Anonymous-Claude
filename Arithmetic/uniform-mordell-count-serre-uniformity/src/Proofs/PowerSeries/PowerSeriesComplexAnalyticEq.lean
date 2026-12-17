module
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic3

@[expose] public section

namespace AuxNs3019

open PowerSeries Complex Filter Topology

private lemma deriv_eq_of_complex_analytic_lem {f g : ℂ → ℂ} {z : ℂ} (hg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w)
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
    have aux_sym_7858 : HasDerivAt (fun w ↦ deriv f (g w) * deriv g w)
        (deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w) w := by
      convert e1.mul e2 using 1
      ring
    exact aux_sym_7858.deriv
  have h3 : deriv (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
      deriv f (g w) * deriv (deriv g) w) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
    obtain ⟨h_step_5611, hfz⟩ := hfg.self_of_nhds
    have a1 : HasDerivAt (fun w ↦ deriv (deriv f) (g w))
        (deriv (deriv (deriv f)) (g z) * deriv g z) z :=
      hfz.deriv.deriv.differentiableAt.hasDerivAt.comp z h_step_5611.differentiableAt.hasDerivAt
    have a2 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g z) * deriv g z) z :=
      hfz.deriv.differentiableAt.hasDerivAt.comp z h_step_5611.differentiableAt.hasDerivAt
    have a3 : HasDerivAt (deriv g) (deriv (deriv g) z) z := h_step_5611.deriv.differentiableAt.hasDerivAt
    have aux_sym_6438 : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) z) z :=
      h_step_5611.deriv.deriv.differentiableAt.hasDerivAt
    have aux_sym_6135 : HasDerivAt (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
        deriv f (g w) * deriv (deriv g) w)
        (deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
          3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
          deriv f (g z) * deriv (deriv (deriv g)) z) z := by
      convert (a1.mul (a3.pow 2)).add (a2.mul aux_sym_6438) using 1
      simp only [Pi.pow_apply]
      push_cast
      ring
    exact aux_sym_6135.deriv
  exact ⟨h1.eq_of_nhds, h1.deriv_eq.trans h2.eq_of_nhds, (h1.deriv.trans h2).deriv_eq.trans h3⟩

private lemma deriv_eq_zero_of_complex_lem_4 {a b c d : ℤ} {z : ℂ} (hz : (c : ℂ) * z + d ≠ 0) :
    2 * deriv (aux_sym_3585 a b c d) z * deriv (deriv (deriv (aux_sym_3585 a b c d))) z -
      3 * deriv (deriv (aux_sym_3585 a b c d)) z ^ 2 = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = (a : ℂ) * d - b * c := ⟨_, rfl⟩
  have ev : ∀ᶠ w in 𝓝 z, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) z).eventually_ne hz
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w + d) c w := fun w ↦ by
    simpa using ((hasDerivAt_id' w).const_mul (c : ℂ)).add_const (d : ℂ)
  have h1 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (aux_sym_3585 a b c d) (δ / ((c : ℂ) * w + d) ^ 2) w := fun w hw ↦ by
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
  have aux_sym_10280 : deriv (aux_sym_3585 a b c d) =ᶠ[𝓝 z] fun w ↦ δ / ((c : ℂ) * w + d) ^ 2 := by
    filter_upwards [ev] with w hw using (h1 w hw).deriv
  have E2 : deriv (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2) =ᶠ[𝓝 z]
      fun w ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3 := by
    filter_upwards [ev] with w hw using (h2 w hw).deriv
  rw [aux_sym_10280.eq_of_nhds, aux_sym_10280.deriv_eq, (h2 z hz).deriv, (aux_sym_10280.deriv.trans E2).deriv_eq, (h3 z hz).deriv]
  field_simp
  ring

private lemma complex_eq_lem_694 (a b c d : ℤ) (z : ℂ) :
    (aux_sym_3585 a b c d z).im = ((a : ℝ) * d - b * c) * z.im / Complex.normSq (c * z + d) := by
  simp only [aux_sym_3585, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma eq_zero_of_complex_lem_23 {x y d1 d2 d3 e1 e2 aux_sym_7858 m1 aux_sym_1112 aux_sym_9946 p1 p2 aux_sym_838 : ℂ}
    (r1 : p1 * d1 = e1 * m1) (r2 : p2 * d1 ^ 2 + p1 * d2 = e2 * m1 ^ 2 + e1 * aux_sym_1112)
    (aux_sym_1252 : aux_sym_838 * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3 =
      aux_sym_7858 * m1 ^ 3 + 3 * e2 * m1 * aux_sym_1112 + e1 * aux_sym_9946)
    (s1 : (2 * d1 * d3 - 3 * d2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2) +
      d1 ^ 4 * (x ^ 2 - 1968 * x + 2654208) = 0)
    (s2 : (2 * e1 * aux_sym_7858 - 3 * e2 ^ 2) * (y ^ 2 * (y - 1728) ^ 2) +
      e1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) = 0)
    (aux_sym_9404 : 2 * m1 * aux_sym_9946 - 3 * aux_sym_1112 ^ 2 = 0) (hd : d1 ≠ 0) :
    (2 * p1 * aux_sym_838 - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) = 0 := by
  have key : ((2 * p1 * aux_sym_838 - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) * d1 ^ 4 = 0 := by
    linear_combination (m1 ^ 4 * (x ^ 2 * (x - 1728) ^ 2)) * s2 +
      (e1 ^ 2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2)) * aux_sym_9404 -
      (p1 ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * s1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
          (aux_sym_838 * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3) +
        (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) *
          ((p1 * d1) ^ 3 + (p1 * d1) ^ 2 * (e1 * m1) + (p1 * d1) * (e1 * m1) ^ 2 +
            (e1 * m1) ^ 3)) * r1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) * (e1 * m1)) * aux_sym_1252 -
      (3 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
        ((p2 * d1 ^ 2 + p1 * d2) + (e2 * m1 ^ 2 + e1 * aux_sym_1112))) * r2
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 4 hd)

theorem aux_sym_8978 {j₀ : ℂ} {ψ : ℂ → ℂ} {τ₀ : ℂ} {a b c d : ℤ}
    (h_step_13602 : 0 < τ₀.im) (aux_sym_6395 : 0 < a * d - b * c) (hj : aux_sym_7319 τ₀ = j₀)
    (hψ : AnalyticAt ℂ ψ 0)
    (hrel : ∀ᶠ τ in 𝓝 τ₀, aux_sym_7319 (aux_sym_3585 a b c d τ) = j₀ + ψ (aux_sym_7319 τ - j₀))
    (hnc : ∀ᶠ τ in 𝓝[≠] τ₀, aux_sym_7319 τ ≠ j₀) :
    ∀ᶠ s in 𝓝 0, aux_sym_7445 j₀ ψ s = 0 := by
  have h_step_17066 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have aux_sym_6739 := congrArg Complex.im h
    have aux_sym_8919 := congrArg Complex.re h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_re, Complex.mul_re, Complex.zero_im, Complex.zero_re] at aux_sym_6739 aux_sym_8919
    have hc : (c : ℝ) = 0 := by
      have : (c : ℝ) * τ₀.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h_step_13602.ne'
    have hd : (d : ℝ) = 0 := by rw [hc] at aux_sym_8919; linarith
    have hc' : c = 0 := by exact_mod_cast hc
    have hd' : d = 0 := by exact_mod_cast hd
    simp [hc', hd'] at aux_sym_6395
  have h_step_11199 : 0 < (aux_sym_3585 a b c d τ₀).im := by
    rw [complex_eq_lem_694]
    have hdet' : (0 : ℝ) < (a : ℝ) * d - b * c := by exact_mod_cast aux_sym_6395
    exact div_pos (mul_pos hdet' h_step_13602) (Complex.normSq_pos.mpr hcd)
  have h_step_55108 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 → AnalyticAt ℂ (aux_sym_3585 a b c d) w := fun w hw ↦ by
    unfold aux_sym_3585
    exact (by fun_prop : AnalyticAt ℂ (fun τ : ℂ ↦ (a : ℂ) * τ + b) w).div (by fun_prop) hw
  have h_step_37314 : ContinuousAt (aux_sym_3585 a b c d) τ₀ := (h_step_55108 τ₀ hcd).continuousAt
  have aux_sym_4735 : ∀ᶠ w in 𝓝 τ₀, 0 < w.im := h_step_17066.mem_nhds h_step_13602
  have aux_sym_2947 : ∀ᶠ w in 𝓝 τ₀, 0 < (aux_sym_3585 a b c d w).im := h_step_37314.eventually (h_step_17066.mem_nhds h_step_11199)
  have aux_sym_3652 : ∀ᶠ w in 𝓝 τ₀, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) τ₀).eventually_ne hcd
  have h_step_19505 := aux_sym_7401 h_step_13602
  have h_step_11969 : Tendsto (fun w ↦ aux_sym_7319 w - j₀) (𝓝 τ₀) (𝓝 0) := by
    have : ContinuousAt (fun w ↦ aux_sym_7319 w - j₀) τ₀ :=
      h_step_19505.continuousAt.sub continuousAt_const
    simpa [hj] using this.tendsto
  have aux_sym_4384 : ∀ᶠ w in 𝓝 τ₀, AnalyticAt ℂ ψ (aux_sym_7319 w - j₀) :=
    h_step_11969.eventually hψ.eventually_analyticAt
  have aux_sym_1538 : ∀ᶠ w in 𝓝[≠] τ₀, deriv aux_sym_7319 w ≠ 0 := by
    rcases h_step_19505.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and aux_sym_4735)
      have hconst : ∀ x ∈ Metric.ball τ₀ ε, aux_sym_7319 x = j₀ := fun x hx ↦ by
        rw [← hj]
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ₀ ε).isPreconnected
          (fun w hw ↦ (aux_sym_7401 (hball w hw).2).differentiableAt
            |>.differentiableWithinAt) (fun w hw ↦ (hball w hw).1) hx (Metric.mem_ball_self hε)
      obtain ⟨x, hx1, hx2⟩ :=
        (hnc.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hε))).exists
      exact hx1 (hconst x hx2)
    · exact h
  have h_step_7688 : ∀ᶠ τ in 𝓝[≠] τ₀, aux_sym_7445 j₀ ψ (aux_sym_7319 τ - j₀) = 0 := by
    have aux_sym_398 := (aux_sym_4735.and (aux_sym_2947.and (aux_sym_3652.and (aux_sym_4384.and hrel)))).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds aux_sym_398, aux_sym_1538] with τ hτ hd
    obtain ⟨h_step_46661, h_step_4673, h_step_28888, -, h_step_3618⟩ := hτ.self_of_nhds
    have hgs : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (fun w ↦ aux_sym_7319 w - j₀) w :=
      hτ.mono fun w hw ↦ (aux_sym_7401 hw.1).sub analyticAt_const
    have aux_sym_6822 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ ψ ((fun w ↦ aux_sym_7319 w - j₀) w) :=
      hτ.mono fun w hw ↦ hw.2.2.2.1
    have h_step_56129 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (aux_sym_3585 a b c d) w :=
      hτ.mono fun w hw ↦ h_step_55108 w hw.2.2.1
    have hfM : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ aux_sym_7319 (aux_sym_3585 a b c d w) :=
      hτ.mono fun w hw ↦ aux_sym_7401 hw.2.1
    obtain ⟨c1, c2, aux_sym_10146⟩ := deriv_eq_of_complex_analytic_lem hgs aux_sym_6822
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := deriv_eq_of_complex_analytic_lem h_step_56129 hfM
    have aux_sym_4289 : deriv (fun w ↦ aux_sym_7319 w - j₀) = deriv aux_sym_7319 :=
      funext fun x ↦ deriv_sub_const j₀
    have hD : deriv (fun w ↦ (aux_sym_7319 ∘ aux_sym_3585 a b c d) w - j₀) =
        deriv (aux_sym_7319 ∘ aux_sym_3585 a b c d) := funext fun x ↦ deriv_sub_const j₀
    have hE : (ψ ∘ fun w ↦ aux_sym_7319 w - j₀) =ᶠ[𝓝 τ]
        fun w ↦ (aux_sym_7319 ∘ aux_sym_3585 a b c d) w - j₀ :=
      hτ.mono fun w hw ↦ by
        simp only [Function.comp_apply, hw.2.2.2.2]
        ring
    have aux_sym_1323 := hE.deriv_eq
    have aux_sym_1492 := hE.deriv.deriv_eq
    have aux_sym_4257 := hE.deriv.deriv.deriv_eq
    rw [hD] at aux_sym_1323 aux_sym_1492 aux_sym_4257
    rw [aux_sym_4289] at c1 c2 aux_sym_10146
    have hx : j₀ + (aux_sym_7319 τ - j₀) = aux_sym_7319 τ := by ring
    have S1 := deriv_eq_zero_of_complex_lem_2 h_step_46661
    have aux_sym_7370 := deriv_eq_zero_of_complex_lem_2 h_step_4673
    have aux_sym_9404 := deriv_eq_zero_of_complex_lem_4 (a := a) (b := b) h_step_28888
    unfold aux_sym_7445
    rw [hx, ← h_step_3618]
    exact eq_zero_of_complex_lem_23 (c1.symm.trans (aux_sym_1323.trans aux_sym_5336)) (c2.symm.trans (aux_sym_1492.trans aux_sym_5555))
      (aux_sym_10146.symm.trans (aux_sym_4257.trans aux_sym_3657)) S1 aux_sym_7370 aux_sym_9404 hd
  have han : AnalyticAt ℂ (aux_sym_7445 j₀ ψ) 0 := by
    have h1 := hψ.deriv
    have h2 := h1.deriv
    have h3 := h2.deriv
    unfold aux_sym_7445
    fun_prop
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · exfalso
    have ht : Tendsto (fun w ↦ aux_sym_7319 w - j₀) (𝓝[≠] τ₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h_step_11969.mono_left nhdsWithin_le_nhds)
        (hnc.mono fun w hw ↦ sub_ne_zero.mpr hw)
    obtain ⟨τ, h1, h2⟩ := ((ht.eventually h).and h_step_7688).exists
    exact h1 h2

end AuxNs3019
