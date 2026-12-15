import Proofs.PolynomialRings.CombinatoricsGraphNs334SumExists64
import Proofs.PolynomialRings.CombinatoricsGraphNs334MvpolyPoly320
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixIff8
import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEventuallyPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334 Filter Topology

variable {g M r : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem ComplexAnalyticNs28.complex_analytic_eq_of_mvpoly_poly_lem (h : ComplexAnalyticNs28 f Λ) (dep : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ),
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧ ∀ z, eval (L (f z)) Q = 0) {p : ι → ℂ}
    (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous r → (∀ z, eval (f z) G = 0) → eval p G = 0) :
    ∃ z, ∃ a : ℂ, p = a • f z := by
  rcases eq_or_ne p 0 with rfl | p₀
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero 0)
  let φ (x : ℂ × (Fin g → ℂ)) : ι → ℂ := x.1 • f x.2
  have matrix_linear_eq_lem_6810 (x) : AnalyticAt ℂ φ x := analyticAt_fst.smul
    ((analytic_prop_of_diff_on_diff_lem_2 isOpen_univ h.differentiable.differentiableOn x.2 trivial).comp analyticAt_snd)
  have sum_ne_zero_of_abs_lem {x : ℂ × (Fin g → ℂ)} (hx : x.1 ≠ 0) : ∀ᶠ y in 𝓝 x, φ y ∈ φ '' {x | x.1 ≠ 0} :=
    (continuous_fst.continuousAt.eventually_ne hx).mono fun y hy => ⟨y, hy, rfl⟩
  have closed : closure (φ '' {x | x.1 ≠ 0}) ⊆ {x | ∃ z, ∃ a : ℂ, x = a • f z} :=
    closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact ⟨x.2, x.1, rfl⟩) h.closed_abs_exists_lem_6
  obtain ⟨w, hw⟩ := polynomial_rings_prop_of_finrank_deriv_lem (τ := Option (Fin g)) (E := ℂ × (Fin g → ℂ)) (by simp [add_comm]) (r := r)
    (T := φ '' {x | x.1 ≠ 0}) (χ := fun _ : Unit => i)
    (by rintro _ ⟨x, hx, rfl⟩ c hc; exact ⟨(c * x.1, x.2), mul_ne_zero hc hx, mul_smul _ _ _⟩)
    (by
      rintro _ ⟨⟨c, z⟩, hc, rfl⟩
      refine ⟨φ, (c, z), matrix_linear_eq_lem_6810 _, rfl, sum_ne_zero_of_abs_lem hc, ?_⟩
      rintro ⟨a, t⟩ core_arithmetic_eq_lem_15176
      rw [show fderiv ℂ φ (c, z) = _ from ((hasFDerivAt_fst (𝕜 := ℂ) (p := (c, z))).smul
        ((h.differentiable z).hasFDerivAt.comp (c, z) hasFDerivAt_snd)).fderiv] at core_arithmetic_eq_lem_15176
      have e : c • fderiv ℂ f z t + a • f z = 0 := by simpa using core_arithmetic_eq_lem_15176
      have ht : t = 0 := h.deriv_eq_zero_fld z t (c⁻¹ * -a) (by
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left e, inv_smul_smul₀ hc])
      have ha : a = 0 := by simpa [ht, h.ne_zero z] using e
      rw [ha, ht, Prod.mk_zero_zero])
    (fun _ => ⟨_, ⟨(1, 0), one_ne_zero, rfl⟩, by simpa [φ] using hi⟩)
    (fun q hq k => by
      obtain ⟨z, a, rfl⟩ := closed hq
      exact ⟨(a, z), left_ne_zero_of_mul (k ()), rfl⟩)
    (by
      rintro G _ ⟨x, hx, rfl⟩ hG _ ⟨y, -, rfl⟩
      exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun x => eval (φ x) G)
        (fun x _ => (AnalyticOnNhd.eval_mvPolynomial G _ trivial).comp (matrix_linear_eq_lem_6810 x)) isPreconnected_univ (z₀ := x) trivial
        ((tendsto_nhdsWithin_iff.2 ⟨(matrix_linear_eq_lem_6810 x).continuousAt, sum_ne_zero_of_abs_lem hx⟩).eventually hG) trivial)
    fun L => (dep L).imp fun Q k => ⟨k.1, k.2.1, by
      rintro _ ⟨x, -, rfl⟩
      rw [map_smul, CoreArithmeticNs2522.mvpoly_poly_eq_lem_864 k.2.1, k.2.2, mul_zero]⟩
  exact closed (polynomial_rings_mem_of_mvpoly_poly_lem_6 hw p₀ fun G hG k =>
    hp G hG fun z => k _ ⟨(1, z), one_ne_zero, one_smul _ _⟩)

private theorem ComplexAnalyticNs28.comp (h : ComplexAnalyticNs28 f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : ComplexAnalyticNs28 (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.deriv_eq_zero_fld z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem mvpoly_poly_ne_zero_lem_310 (h : MatrixLinearNs1282 Ω) (hM : M ≠ 0) (h₂ : Even M)
    (L : (MatrixLinearNs1568 (Fin g) M → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ)) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (wittSubspaceDef_174 g M) ∧ ∀ a, eval (L (core_arithmetic_nonempty_lem M Ω a)) Q = 0 := by
  obtain ⟨R, hR, hi⟩ := MatrixLinearNs122.mvpoly_poly_lin_indep_prop_lem (κ := Option (Fin g)) (((g + 1) * M ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hR
  refine MatrixLinearNs122.mvpoly_poly_ne_zero_lem_94 (fun a => L (core_arithmetic_nonempty_lem M Ω a)) hR hi fun hi => ?_
  have e := AbelianHeightsNs520.card_le_of_matrix_lem_2 h h₂ hM (by positivity) (fun u => AbelianHeightsNs520.eval (x := fun a => L (core_arithmetic_nonempty_lem M Ω a)) (w := 1)
    (fun v => by
      have e : (fun a => L (core_arithmetic_nonempty_lem M Ω a) v) =
          ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => core_arithmetic_nonempty_lem M Ω a b := by
        funext x
        rw [LinearMap.pi_apply_eq_sum_univ]
        simp [mul_comm]
      rw [e]
      exact Finset.sum_induction _ _ (fun _ _ => AbelianHeightsNs520.add) AbelianHeightsNs520.mvpoly_poly_eq_lem_20 fun b _ =>
        (AbelianHeightsNs520.const _).mul (witt_subspace_eq_lem_2652 h h₂ b)) (hR u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem complex_analytic_eq_of_mvpoly_poly_lem_18 (h : Siegel Ω) (hM : M ≠ 0) (h₂ : Even M) {p : CoreArithmeticNs3768 g M → ℂ}
    (hp : ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (wittSubspaceDef_174 g M) → (∀ z, eval (matrixDef_362 M Ω z) G = 0) →
      eval p G = 0) : ∃ z, ∃ a : ℂ, p = a • matrixDef_362 M Ω z := by
  obtain ⟨P, hP⟩ := MatrixLinearNs1282.polynomial_rings_prop_lem_1754 h
  let L : (MatrixLinearNs1568 (Fin g) M → ℂ) ≃L[ℂ] (MatrixLinearNs1568 (Fin g) M → ℂ) := .piCongrRight fun b =>
    .unitsEquivAut ℂ (Units.mk0 (coreArithmeticDef_2526 b) (matrix_linear_ne_zero_lem_362 _))
  have link (w) : ∃ (a : V (Fin g)) (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧ convex_measure_exists_lem_240 Ω a = (M : ℂ) • w ∧ core_arithmetic_nonempty_lem M Ω a = c • abelianHeightsDef_556 M Ω w ∧
      matrixDef_362 M Ω ((M : ℂ) • w) = d • L (abelianHeightsDef_556 M Ω w) := by
    obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
    have e₁ : convex_measure_exists_lem_240 Ω ((M : ℝ) • a) = (M : ℂ) • convex_measure_exists_lem_240 Ω a := by rw [matrix_linear_eq_lem_5394, Complex.ofReal_natCast]
    have e₂ : core_arithmetic_nonempty_lem M Ω ((M : ℝ) • a) = _ := Eq.trans (funext fun b => witt_subspace_ne_zero_lem_248 h _ b) (MatrixLinearNs1282.complex_analytic_eq_lem_190 h M a)
    obtain ⟨d, d₀, hd⟩ := convex_measure_eq_lem_4886 (M := M) h ((M : ℝ) • a)
    refine ⟨_, _, _, matrix_linear_ne_zero_lem_362 _, mul_ne_zero d₀ (matrix_linear_ne_zero_lem_362 (M ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a))), e₁, e₂,
      funext fun b => ?_⟩
    rw [← e₁, hd, e₂]
    change _ = _ * (abelianHeightsDef_556 M Ω (convex_measure_exists_lem_240 Ω a) b * coreArithmeticDef_2526 b)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨w, a, rfl⟩ := ((core_arithmetic_eq_lem_1250 h h₂ hM).comp L).complex_analytic_eq_of_mvpoly_poly_lem (r := wittSubspaceDef_174 g M) (p := p)
    (fun A => (mvpoly_poly_ne_zero_lem_310 h hM h₂ (A ∘ₗ L.toLinearEquiv.toLinearMap)).imp fun Q k => ⟨k.1, k.2.1, fun w => by
      obtain ⟨a, c, -, c₀, -, -, e, -⟩ := link w
      have := k.2.2 a
      rw [e, map_smul, CoreArithmeticNs2522.mvpoly_poly_eq_lem_864 k.2.1] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c₀)⟩)
    fun G hG k => hp G hG fun z => by
      obtain ⟨-, -, d, -, -, -, -, e⟩ := link ((M : ℂ)⁻¹ • z)
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 hM)] at e
      rw [e, CoreArithmeticNs2522.mvpoly_poly_eq_lem_864 hG]
      exact mul_eq_zero_of_right _ (k _)
  obtain ⟨-, -, d, -, d₀, -, -, e⟩ := link w
  exact ⟨_, a * d⁻¹, by rw [e, mul_smul, inv_smul_smul₀ d₀]; rfl⟩

end CoreArithmeticNs2522
