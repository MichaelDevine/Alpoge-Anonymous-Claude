import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Proofs.PolynomialRings.CombinatoricsGraphNs334CoeffLeMvpoly
import Proofs.PolynomialRings.CombinatoricsGraphNs334CoprimeEqPart2

namespace CombinatoricsGraphNs334

open MvPolynomial Module Filter Topology

private theorem sum_exists_lem_64 {κ τ : Type} [Fintype κ] [Fintype τ] {T : Set (κ → ℂ)}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T) {w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} {l : (κ → ℂ) →ₗ[ℂ] ℂ}
      {C : ℝ}
    (prop : ∀ p ∈ T, ‖p‖ ≤ C * ‖w p‖) {Q : Polynomial (MvPolynomial τ ℂ)} {D : MvPolynomial τ ℂ}
      (mon : Q.Monic)
    (CoreArithmeticNs646 : D ≠ 0) (hQ : ∀ p ∈ T, Q.eval₂ (eval (w p)) (l p) = 0) (all : ∀ x, eval x D ≠ 0 →
      ∃ s : Finset ℂ,
      s.card = Q.natDegree ∧ ∀ v ∈ s, ∃ p ∈ T, w p = x ∧ l p = v) :
    ∃ G : MvPolynomial (Option τ) ℂ, G.IsHomogeneous Q.natDegree ∧
      G.coeff (Finsupp.single none Q.natDegree) ≠ 0 ∧
      ∀ z, eval z G = 0 ↔ ∃ q ∈ closure T, z = fun o => o.elim (l q) (w q) := by
  let Ψ : (κ → ℂ) →ₗ[ℂ] (Option τ → ℂ) :=
    LinearMap.pi fun o => o.elim l fun t => LinearMap.proj t ∘ₗ w
  have hΨ (q) : Ψ q = fun o => o.elim (l q) (w q) := funext fun o => by cases o <;> rfl
  have h_cont_hyp_244 : Continuous Ψ := Ψ.continuous_of_finiteDimensional
  obtain ⟨G, hG, MatrixLinearNs1222, zero⟩ := mvpoly_poly_coeff_ne_zero_lem_32 (T := Ψ '' T)
    (by rintro _ ⟨p, hp, rfl⟩ c hc; exact ⟨_, cone p hp c hc,
      map_smul _ _ _⟩) LinearMap.id mon le_rfl
    (by rintro _ ⟨p, hp, rfl⟩; exact hQ p hp)
  refine ⟨G, hG, MatrixLinearNs1222, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · have hz' := polynomial_rings_mem_of_mvpoly_poly_lem_176 hG MatrixLinearNs1222 zero CoreArithmeticNs646 (fun x hx => (all x hx).imp fun s hs =>
      ⟨hs.1, fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨p, hp, rfl, rfl⟩ := hs.2 v core_arithmetic_eq_lem_15176
      exact ⟨p, hp, hΨ p⟩⟩) hz
    have cp : IsCompact (Ψ '' (closure T ∩ Metric.closedBall 0 (|C| * (‖z‖ + 1)))) :=
      ((isCompact_closedBall _ _).inter_left isClosed_closure).image h_cont_hyp_244
    obtain ⟨q, ⟨hq, -⟩, e⟩ := cp.isClosed.closure_subset_iff.2 (by
      rintro _ ⟨hb, p, hp, rfl⟩
      refine ⟨p, ⟨subset_closure hp,
        mem_closedBall_zero_iff.2 ((prop p hp).trans (mul_le_mul (le_abs_self C)
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun t =>
          ?_) (norm_nonneg _) (abs_nonneg _)))⟩, rfl⟩
      exact (norm_le_pi_norm (Ψ p) (some t)).trans (mem_ball_zero_iff.1 hb).le)
      (Metric.isOpen_ball.inter_closure (s := Metric.ball 0 (‖z‖ + 1)) ⟨by simp, hz'⟩)
    exact ⟨q, hq, e.symm.trans (hΨ q)⟩
  · rintro ⟨q, hq, rfl⟩
    rw [← hΨ]
    exact (isClosed_eq ((MvPolynomial.continuous_eval G).comp h_cont_hyp_244)
      continuous_const).closure_subset_iff.2
      (fun p hp => zero _ ⟨p, hp, rfl⟩) hq

theorem polynomial_rings_prop_of_finrank_deriv_lem {κ τ γ E : Type} [Fintype κ] [Fintype τ] [Fintype γ] [Nonempty γ]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (κ →
      ℂ)} {r : ℕ}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T)
    (artin_galois_eq_lem_7100 : ∀ p ∈ T, ∃ (φ : E → κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v = 0 → v = 0)
    {χ : γ → κ} (hχ : ∀ c, ∃ p ∈ T, p (χ c) ≠ 0) (closed : ∀ p ∈ closure T, (∀ c, p (χ c) ≠ 0) →
      p ∈ T)
    (identity : ∀ G : MvPolynomial κ ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T,
      eval q G = 0)
    (dep : ∀ L : (κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ), ∀ l : (κ → ℂ) →ₗ[ℂ] ℂ,
      ∃ (G : MvPolynomial (Option τ) ℂ) (n : ℕ), n ≤ r ∧ G.IsHomogeneous n ∧
        G.coeff (Finsupp.single none n) ≠ 0 ∧
        ∀ z, eval z G = 0 ↔ ∃ q ∈ closure T, z = fun o => o.elim (l q) (w q) := by
  classical
  let A (l : (κ → ℂ) →ₗ[ℂ] ℂ) : (κ → ℂ) →L[ℂ] (Option κ → ℂ) :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun o => o.elim l LinearMap.proj)
  have hA (l) (p : κ → ℂ) : A l p ∘ some = p := rfl
  have val_exists_lem_60 (l) : ∀ p ∈ A l '' T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ A l '' T) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨φ, e, matrix_linear_eq_lem_6810, rfl, mem, core_arithmetic_eq_lem_19028⟩ := artin_galois_eq_lem_7100 p hp
    refine ⟨A l ∘ φ, e, ((A l).analyticAt _).comp matrix_linear_eq_lem_6810, rfl, mem.mono fun x hx => ⟨_, hx, rfl⟩,
      fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_19028 v ?_⟩
    rwa [((A l).hasFDerivAt.comp e matrix_linear_eq_lem_6810.differentiableAt.hasFDerivAt).fderiv] at core_arithmetic_eq_lem_15176
  have h_step_hyp_6540 (l) (L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ)) : ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧ ∀ p ∈ A l '' T, eval (L p) P = 0 := by
    obtain ⟨P, h₁, h₂, h₃⟩ := dep (L ∘ₗ (A l).toLinearMap)
    exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨w, C, prop, free⟩ := complex_analytic_prop_of_mvpoly_poly_lem_30 hτ
    (Set.Nonempty.image _ ((hχ (Classical.arbitrary γ)).imp fun _ h => h.1)) (val_exists_lem_60 0) (h_step_hyp_6540 0)
  replace prop : ∀ p ∈ T, ‖p‖ ≤ C * ‖w p‖ := fun p hp => prop _ ⟨p, hp, rfl⟩
  refine ⟨w, fun l => ?_⟩
  have emb : IsClosedEmbedding (A l) := LinearMap.isClosedEmbedding_of_injective
    (f := (A l).toLinearMap) (LinearMap.ker_eq_bot.2 fun p q h =>
      (hA l p).symm.trans (congrArg (· ∘ some) h))
  obtain ⟨Q, D, mon, deg, CoreArithmeticNs646, hQ, all⟩ :=
    complex_analytic_prop_of_finrank_deriv_lem hτ (val_exists_lem_60 l) (o := fun c => some (χ c))
    (C := ‖LinearMap.toContinuousLinearMap l‖) (C' := C) (u := w)
    (fun c => (hχ c).elim fun p h => ⟨_, ⟨p, h.1, rfl⟩, h.2⟩)
    (fun p hp h => by
      obtain ⟨q, hq, rfl⟩ := emb.closure_image_eq T ▸ hp
      exact ⟨q, closed q hq h, rfl⟩)
    (by rintro _ ⟨p, -, rfl⟩; exact (LinearMap.toContinuousLinearMap l).le_opNorm p)
    (by
      rintro G _ ⟨p, hp, rfl⟩ h _ ⟨q, hq, rfl⟩
      have e (x : κ → ℂ) : eval x (aeval (fun o : Option κ => o.elim
          (∑ i, MvPolynomial.C (l (Pi.single i 1)) * X i) X) G) = eval (A l x) G := by
        rw [← coe_aeval_eq_eval, RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval,
          ← coe_aeval_eq_eval, RingHom.coe_coe]
        refine congrArg (fun y => aeval y G) (funext fun o => ?_)
        cases o with
        | none =>
          change _ = l x
          conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
          simp [mul_comm]
        | some i => exact aeval_X _ _
      rw [← e]
      refine identity _ p hp ?_ q hq
      simp only [e]
      exact ((A l).continuous.continuousWithinAt.tendsto_nhdsWithin (Set.mapsTo_image _
        _)).eventually h)
    (h_step_hyp_6540 l) (by rintro _ ⟨p, hp, rfl⟩; exact prop p hp)
    fun q h => free q (by rintro _ ⟨p, hp, rfl⟩; exact h (A l p) ⟨p, hp, rfl⟩)
  obtain ⟨G, hG⟩ :=
    sum_exists_lem_64 cone (l := l) prop mon CoreArithmeticNs646 (fun p hp => hQ (A l p) ⟨p, hp, rfl⟩) fun x hx =>
    (all x hx).imp fun s hs => ⟨hs.1, fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := hs.2 v core_arithmetic_eq_lem_15176
      exact ⟨p, hp, h⟩⟩
  exact ⟨G, _, deg, hG⟩

end CombinatoricsGraphNs334

namespace CombinatoricsGraphNs334

open MvPolynomial

private theorem polynomial_rings_eq_lem_6478 {σ : Type} [Fintype σ] {H : Set (σ →
    ℂ)} {a b : MvPowerSeries σ ℂ}
    {F : (σ → ℂ) → ℂ} (ha : PolynomialRingsNs2194 H a F) (hb : PolynomialRingsNs2194 H b F) (hH : IsOpen H)
      (coeff_ne_zero_of_val_lem : H.Nonempty)
    (hs : ∀ ξ ∈ H, ∀ t : ℝ, (fun j => ξ j + t) ∈ H) : a = b := by
  refine sub_eq_zero.1 (PolynomialRingsNs2194.polynomial_rings_eq_zero_lem_8 (fun ξ hξ => ?_) hH coeff_ne_zero_of_val_lem hs)
  simpa only [map_sub, sub_mul, sub_self] using (ha ξ hξ).sub (hb ξ hξ)

theorem System.coeff_deg_eq_zero_of_mvpoly_poly_lem_2 {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B)
    (coeff_ne_zero_of_val_lem : X.domain.Nonempty) {o : S} {a : ι → MvPowerSeries σ ℂ}
    (ha : ∀ i, PolynomialRingsNs2194 X.domain (a i) fun ξ => X.value o ξ i)
    (lin : ∀ s i, ∃ (c : ℂ) (j : ι), ∀ ξ ∈ X.domain, X.value o ξ i = c * X.value s ξ j)
    {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) : (∀ q ∈ X.cone_2, eval q G = 0) ↔
      ∀ d : σ →₀ ℕ, d.degree ≤ B ^ 3 * k → MvPowerSeries.coeff d (aeval a G) = 0 := by
  have hs : ∀ η ∈ X.domain, ∀ t : ℝ, (fun j => η j + t) ∈ X.domain :=
    fun η hη t => X.abelian_heights_mem_lem_42 η hη t (by simp)
  refine ⟨fun h d _ => ?_, fun h => ?_⟩
  · rw [PolynomialRingsNs2194.polynomial_rings_eq_zero_lem_8 (a := aeval a G) (fun η hη => ?_) X.isOpen coeff_ne_zero_of_val_lem hs, map_zero]
    simpa only [h _ ⟨o, η, hη, 1, one_ne_zero, (one_smul _ _).symm⟩] using PolynomialRingsNs2194.aeval ha G η
      hη
  classical
  choose c j e using lin
  let P : S → MvPolynomial ι ℂ := fun s => aeval (fun i => C (c s i) * MvPolynomial.X (j s i)) G
  have hP (s) : (P s).IsHomogeneous k := by
    simpa only [one_mul] using hG.aeval (fun i => C (c s i) * MvPolynomial.X (j s i)) fun i =>
      (isHomogeneous_X ℂ (j s i)).C_mul (c s i)
  have h₁ (s) : ∀ ξ ∈ X.domain, eval (X.value s ξ) (P s) = eval (X.value o ξ) G := fun ξ hξ => by
    have := aeval_bind₁ (X.value s ξ) (fun i => C (c s i) * MvPolynomial.X (j s i)) G
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
      ← e s _ ξ hξ] at this
    exact this
  have h₂ (s) : aeval (X.core_arithmetic_eq_lem_24118 s) (P s) = aeval a G := by
    refine polynomial_rings_eq_lem_6478 (PolynomialRingsNs2194.aeval (X.coeff_deg_eq_lem_10 s) (P s)) (fun ξ hξ =>
      ?_) X.isOpen coeff_ne_zero_of_val_lem hs
    simpa only [h₁ s ξ hξ] using PolynomialRingsNs2194.aeval ha G ξ hξ
  have h₃ := X.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (IsHomogeneous.prod Finset.univ P (fun _ => k) fun s _ =>
    hP s) fun s d hd => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), map_mul, h₂, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [h p.1 (le_trans ?_ (hd.trans ?_)), zero_mul]
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add]
      exact Nat.le_add_right _ _
    · rw [Finset.sum_const, smul_eq_mul, pow_succ B 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ X.card_le_lem_416)
  obtain ⟨h_poly_hyp_58, h₀⟩ := coeff_ne_zero_of_val_lem
  have h₄ := X.mvpoly_poly_iff_lem_6 ⟨_, o, h_poly_hyp_58, h₀, 1, one_ne_zero, rfl⟩ h₃ o
  rw [map_prod, Finset.prod_eq_zero_iff] at h₄
  obtain ⟨s, -, h₄⟩ := h₄
  rintro _ ⟨t, ξ, hξ, b, -, rfl⟩
  obtain ⟨η, hη, b', -, e₁⟩ := X.conjugate t o ξ hξ
  obtain ⟨ζ, hζ, b'', -, e₂⟩ := X.conjugate s o η hη
  have h₅ := PolynomialRingsNs2194.aeval (X.coeff_deg_eq_lem_10 o) (P s) ζ hζ
  simp only [h₄, map_zero, zero_mul] at h₅
  rw [e₁, smul_smul, mvpoly_poly_eq_lem_864 hG, ← h₁ s η hη, e₂,
    mvpoly_poly_eq_lem_864 (hP s),
    h₅.unique hasSum_zero, mul_zero, mul_zero]

end CombinatoricsGraphNs334
