import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334CombinatoricsGraphEqPart2
import Proofs.MatrixLinear.CombinatoricsGraphNs334MvpolyPolyEq
import Proofs.MatrixLinear.CombinatoricsGraphNs334PolyDerivExists
import Proofs.PolynomialRings.CombinatoricsGraphNs334DerivEqMvpoly

namespace CombinatoricsGraphNs334

open MvPolynomial Module Filter Topology

theorem complex_analytic_prop_of_mvpoly_poly_lem_30 {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ} (coeff_ne_zero_of_val_lem : T.Nonempty)
    (artin_galois_eq_lem_7100 : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧ (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧ P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ (u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) (C : ℝ), (∀ p ∈ T, ‖p ∘ some‖ ≤ C * ‖u (p ∘ some)‖) ∧
      ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (u (p ∘ some)) q = 0) → q = 0 := by
  classical
  let π : (Option κ → ℂ) →ₗ[ℂ] (κ → ℂ) := LinearMap.funLeft ℂ ℂ some
  obtain ⟨p₀, hp₀⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨φ₀, e₀, h_step_hyp_33486, -, mem₀, h_step_hyp_11242⟩ := artin_galois_eq_lem_7100 p₀ hp₀
  obtain ⟨u, C', inj, prop⟩ := matrix_linear_iff_lem_506 (T := π '' T) (A := π ∘ₗ (fderiv ℂ φ₀ e₀).toLinearMap) hτ
    ((injective_iff_map_eq_zero _).2 h_step_hyp_11242) (r := r) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := dep (L ∘ₗ π)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  let w := u ∘ₗ π
  have free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (w p) q = 0) → q = 0 := fun q hq => by
    obtain ⟨s, h₁, h₂, h₃⟩ := schemes_curves_prop_of_ideal_lem_288 w hτ h_step_hyp_33486 ((injective_iff_map_eq_zero _).1 inj)
    have h₄ : ∀ᶠ x in 𝓝 (w (φ₀ e₀)), φ₀ (s x) ∈ T := h₁.continuousAt.eventually (h₂.symm ▸ mem₀)
    refine MvPolynomial.funext fun x => ?_
    refine (AnalyticOnNhd.eval_mvPolynomial q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (z₀ := w (φ₀ e₀)) trivial ?_ trivial
    filter_upwards [h₃, h₄] with z a b
    simpa [a] using hq _ b
  exact ⟨u, C', fun p hp => prop _ ⟨p, hp, rfl⟩, free⟩

theorem complex_analytic_prop_of_finrank_deriv_lem {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ} {C C' : ℝ}
    (artin_galois_eq_lem_7100 : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧ (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    {γ : Type} [Fintype γ] [Nonempty γ] {o : γ → Option κ} (hf : ∀ c, ∃ p ∈ T, p (o c) ≠ 0)
    (closed : ∀ p ∈ closure T, (∀ c, p (o c) ≠ 0) → p ∈ T) (bound : ∀ p ∈ T, ‖p none‖ ≤ C * ‖p ∘ some‖)
    (identity : ∀ G : MvPolynomial (Option κ) ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T, eval q G = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧ P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0)
    {u : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} (prop : ∀ p ∈ T, ‖p ∘ some‖ ≤ C' * ‖u (p ∘ some)‖)
    (free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (u (p ∘ some)) q = 0) → q = 0) :
    ∃ (Q : Polynomial (MvPolynomial τ ℂ)) (D : MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ r ∧ D ≠ 0 ∧
      (∀ p ∈ T, Q.eval₂ (eval (u (p ∘ some))) (p none) = 0) ∧ ∀ x, eval x D ≠ 0 → ∃ s : Finset ℂ,
        s.card = Q.natDegree ∧ ∀ v ∈ s, ∃ p ∈ T, u (p ∘ some) = x ∧ p none = v := by
  classical
  let w := u ∘ₗ LinearMap.funLeft ℂ ℂ some
  have mvpolyPolyDef_574 : Continuous w := w.continuous_of_finiteDimensional
  choose Δ R h_ne_zero_hyp_52 derivDef_48 rR zmodDef_400 using fun c => mvpoly_poly_exists_lem_204 w (fun G H h => by
    refine or_iff_not_imp_left.2 fun hG => ?_
    push Not at hG
    obtain ⟨p, hp, hG⟩ := hG
    refine identity H p hp ?_
    filter_upwards [((MvPolynomial.continuous_eval G).continuousAt.eventually_ne hG).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q a b
    simpa [a] using h q b) free dep (hf c)
  obtain ⟨D, P, CoreArithmeticNs646, deg, root, simple⟩ : ∃ (D : MvPolynomial τ ℂ) (P : Option κ → Polynomial (MvPolynomial τ ℂ)),
      D ≠ 0 ∧ (∀ i, (P i).natDegree ≤ r) ∧ (∀ p ∈ T, ∀ i, (P i).eval₂ (eval (w p)) (p i) = 0) ∧
      ∀ p ∈ closure T, eval (w p) D ≠ 0 → (∀ c, p (o c) ≠ 0) ∧ ∀ i, (P i).derivative.eval₂ (eval (w p)) (p i) ≠ 0 := by
    refine ⟨∏ c, Δ c, R (Classical.arbitrary γ), Finset.prod_ne_zero_iff.2 fun c _ => h_ne_zero_hyp_52 c, derivDef_48 _, rR _,
      fun p hp h => ?_⟩
    rw [map_prod, Finset.prod_ne_zero_iff] at h
    exact ⟨fun c => (zmodDef_400 c p hp (h c (Finset.mem_univ _))).1, (zmodDef_400 _ p hp (h _ (Finset.mem_univ _))).2⟩
  obtain ⟨p₁, hp₁, hD⟩ : ∃ p ∈ T, eval (w p) D ≠ 0 := by
    by_contra h
    push Not at h
    exact CoreArithmeticNs646 (free D h)
  let Ψ : (Option κ → ℂ) → (τ → ℂ) × ℂ := fun p => (w p, p none)
  have h_cont_hyp_244 : Continuous Ψ := mvpolyPolyDef_574.prodMk (continuous_apply none)
  have b₁ : ∀ p ∈ T, ‖p ∘ some‖ ≤ |C'| * ‖w p‖ := fun p hp =>
    (prop p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨Q, mon, logSumDef_26, hQ, all⟩ := mvpoly_poly_le_of_diff_deriv_lem (Z := Ψ '' T) (D := D) (P := P none) (C := |C| * |C'|)
    (by rintro _ ⟨p, hp, rfl⟩; exact root p hp none)
    (by rintro _ ⟨p, hp, rfl⟩ h; exact (simple p (subset_closure hp) h).2 none)
    (by
      rintro _ ⟨p, hp, rfl⟩ h
      obtain ⟨φ, e, matrix_linear_eq_lem_6810, rfl, mem, core_arithmetic_eq_lem_19028⟩ := artin_galois_eq_lem_7100 p hp
      obtain ⟨s, h₁, h₂, h₃⟩ := schemes_curves_prop_of_ideal_lem_288 w hτ matrix_linear_eq_lem_6810 fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_19028 v (funext fun i =>
        deriv_eq_zero_of_mvpoly_poly_lem_34 w matrix_linear_eq_lem_6810 (mem.mono fun x hx => root _ hx (some i))
          ((simple _ (subset_closure hp) h).2 _) core_arithmetic_eq_lem_15176)
      refine ⟨fun x => φ (s x) none, ?_, by simp only [Ψ, h₂], ?_⟩
      · exact differentiableAt_pi.1 ((h₂.symm ▸ matrix_linear_eq_lem_6810.differentiableAt).comp _ h₁) none
      · filter_upwards [h₃, h₁.continuousAt.eventually (h₂.symm ▸ mem)] with x a b
        exact ⟨_, b, Prod.ext a rfl⟩)
    (fun z hz h => by
      have cp : IsCompact (Ψ '' (closure T ∩ Metric.closedBall 0 ((|C'| + 1) * (‖z‖ + 1)))) :=
        ((isCompact_closedBall _ _).inter_left isClosed_closure).image h_cont_hyp_244
      have hz' : z ∈ closure (Metric.ball 0 (‖z‖ + 1) ∩ Ψ '' T) :=
        Metric.isOpen_ball.inter_closure ⟨by simp, hz⟩
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := cp.isClosed.closure_subset_iff.2 (by
        rintro _ ⟨hb, p, hp, rfl⟩
        rw [mem_ball_zero_iff] at hb
        have n₁ : ‖w p‖ ≤ ‖z‖ + 1 := (norm_fst_le (Ψ p)).trans hb.le
        have n₂ : ‖p none‖ ≤ ‖z‖ + 1 := (norm_snd_le (Ψ p)).trans hb.le
        have n₃ := mul_le_mul_of_nonneg_left n₁ (abs_nonneg C')
        have n₄ : 0 ≤ |C'| * (‖z‖ + 1) := by positivity
        refine ⟨p, ⟨subset_closure hp, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 ?_)⟩, rfl⟩
        rintro (_ | i)
        · linarith
        · linarith [norm_le_pi_norm (p ∘ some) i, b₁ p hp, norm_nonneg z, show ‖p (some i)‖ = ‖(p ∘ some) i‖ from rfl]) hz'
      exact ⟨p, closed p hp (simple p hp h).1, rfl⟩)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [mul_assoc]
      exact (bound p hp).trans (mul_le_mul (le_abs_self _) (b₁ p hp) (norm_nonneg _) (abs_nonneg _))) hD
  let l : τ → MvPolynomial (Option κ) ℂ := fun j => ∑ i, MvPolynomial.C (w (Pi.single i 1) j) * X i
  have hl : ∀ p j, eval p (l j) = w p j := fun p j => by
    conv_rhs => rw [pi_eq_sum_univ' p, map_sum]
    simp [l, mul_comm]
  have hG : ∀ p, eval p (Q.eval₂ (aeval l).toRingHom (X none)) = Q.eval₂ (eval (w p)) (p none) := fun p => by
    rw [Polynomial.hom_eval₂, eval_X]
    congr 1
    exact ringHom_ext (fun c => by simp) fun j => by simp [hl]
  refine ⟨Q, D, mon, logSumDef_26.trans (deg none), CoreArithmeticNs646, fun p hp => (hG p).symm.trans ?_, fun x hx => (all x hx).imp
    fun s hs => ⟨hs.1, fun v core_arithmetic_eq_lem_15176 => (hs.2 v core_arithmetic_eq_lem_15176).imp fun p hp => ⟨hp.1, Prod.ext_iff.1 hp.2⟩⟩⟩
  refine identity _ p₁ hp₁ ?_ p hp
  filter_upwards [(mvpolyPolyDef_574.continuousAt.eventually hQ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q a b
  rw [hG]
  exact a _ ⟨q, b, rfl⟩

end CombinatoricsGraphNs334
