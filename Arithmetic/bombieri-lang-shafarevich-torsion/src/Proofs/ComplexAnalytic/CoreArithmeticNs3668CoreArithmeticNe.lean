import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.MatrixLinear.CoreArithmeticNs3214Hat
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs3668
variable {n : ℕ} {Z X : MatrixLinearNs2890 n} {ψ : Z.M → X.M} {Ω F : Z.M → ℂ} {c d : ComplexAnalyticNs64 n Z.M} {c' d' : ComplexAnalyticNs64 n X.M} {z : Z.M} {f g : E n → ℂ}

theorem core_arithmetic_ne_zero_lem_178 (C : PolynomialRingsNs32) (hc : IsDiffMemPred c) (h : z ∈ c.source) : (matrix_linear_eq_lem_128 (toP c (c z))).det ≠ 0 := fun e => by
  have p := ((C.D1 n Z).2.2.1 c ((C.D1 n Z).1 c hc).1 _ (c.map_source h)).2.2
  rw [((C.MatrixLinearNs1222 n).1 _ (ArtinGaloisNs94.diff_det_mem_lem C hc h)).1, e] at p
  simp at p

theorem det_deriv_eq_lem_6 (C : PolynomialRingsNs32) (hψ : IsPolynomialRingsEqPred4 ψ F) (h : Pair ψ c c' z) : (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ z)).det * (matrix_linear_eq_lem_128 (toP c (c z))).det =
    (matrix_linear_eq_lem_128 (toP c' (c' (ψ z)))).det * (matrix_linear_eq_lem_128 (fderiv ℝ (core_arithmetic_eq_lem_236 ψ c c') (c z))).det := by
  rw [← Matrix.det_mul, ← Matrix.det_mul, ← ((C.MatrixLinearNs1222 n).1 _ (ArtinGaloisNs94.deriv_eq_lem_288 C hψ z)).2.2.1, ← ((C.MatrixLinearNs1222 n).1 _ (ArtinGaloisNs94.diff_det_mem_lem C h.2.1 h.2.2.2)).2.2.1,
    ArtinGaloisNs94.sum_eq_lem_20 C hψ h]

def PolynomialRingsNs280 (ψ : Z.M → X.M) (Ω : Z.M → ℂ) (c : ComplexAnalyticNs64 n Z.M) (c' : ComplexAnalyticNs64 n X.M) (f : E n → ℂ) (x : Z.M) : Prop :=
  Pair ψ c c' x ∧ DifferentiableAt ℂ f (c x) ∧ (matrix_linear_eq_lem_128 (toP c' (c' (ψ x)))).det * Ω x = f (c x) * (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ x)).det

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (C : PolynomialRingsNs32) (hψ : Continuous ψ) (h : ∀ᶠ x in 𝓝 z, PolynomialRingsNs280 ψ Ω c c' f x) (k : ∀ᶠ x in 𝓝 z, PolynomialRingsNs280 ψ Ω d d' g x)
    (fr : ¬ ∀ᶠ x in 𝓝 z, (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ x)).det = 0) :
    (matrix_linear_eq_lem_128 (toP c' (c' (ψ z)))).det * (g (d z) / (matrix_linear_eq_lem_128 (toP d' (d' (ψ z)))).det) = f (c z) := by
  obtain ⟨p, pf, -⟩ := h.self_of_nhds
  obtain ⟨q, h_step_hyp_29786, -⟩ := k.self_of_nhds
  have h2 : IsMatrixLinearEventuallyPred26 (d' ∘ c'.symm) (c' (ψ z)) := ArtinGaloisNs94.matrix_linear_prop_of_diff_lem p.2.2.2 (by
    filter_upwards [c'.open_source.mem_nhds p.2.2.2, d'.open_source.mem_nhds q.2.2.2] with x h3 h4
    exact (ArtinGaloisNs94.polynomial_rings_prop_of_matrix_det_lem_6 C p.2.1 q.2.1 h3 h4).1)
  have t1 : ContinuousAt (fun x => (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c' d' (c' (ψ x)))).det * g (d x)) z :=
    (ContinuousAt.comp (f := fun x => c' (ψ x)) (ArtinGaloisNs94.diff_det_deriv_eq_lem C h2).continuousAt ((c'.continuousAt p.2.2.2).comp hψ.continuousAt)).mul
      (h_step_hyp_29786.continuousAt.comp (d.continuousAt q.2.2.1))
  have t2 : ContinuousAt (fun x => f (c x)) z := pf.continuousAt.comp (c.continuousAt p.2.2.1)
  have e := tendsto_nhds_unique_of_frequently_eq t1 t2 (((not_eventually.1 fr).and_eventually (h.and k)).mono fun x ⟨a, b, b'⟩ => by
    refine mul_right_cancel₀ a ?_
    rw [← b.2.2, mul_assoc, ← b'.2.2, (ArtinGaloisNs94.polynomial_rings_prop_of_matrix_det_lem_6 C p.2.1 q.2.1 b.1.2.2.2 b'.1.2.2.2).2]
    ring)
  have := core_arithmetic_ne_zero_lem_178 C q.2.1 q.2.2.2
  rw [(ArtinGaloisNs94.polynomial_rings_prop_of_matrix_det_lem_6 C p.2.1 q.2.1 p.2.2.2 q.2.2.2).2]
  refine Eq.trans ?_ e
  field_simp

theorem sum_eq_of_matrix_lem_2 (a : AnalyticAt ℂ f (c z)) (hz : z ∈ c.source) (h : ¬ ∀ᶠ x in 𝓝 z, f (c x) = 0) :
    ∀ᶠ x in 𝓝 z, x ∈ c.source → ¬ ∀ᶠ x' in 𝓝 x, f (c x') = 0 := by
  obtain ⟨ε, e0, hb⟩ := Metric.eventually_nhds_iff_ball.1 a.eventually_analyticAt
  filter_upwards [(c.continuousAt hz).preimage_mem_nhds (Metric.ball_mem_nhds _ e0)] with x hx xs q
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Metric.ball (c z) ε) hb (convex_ball _ _).isPreconnected hx
    ((c.eventually_nhds (fun y => f y = 0) xs).2 q)
  exact h ((c.eventually_nhds (fun y => f y = 0) hz).1 (mem_of_superset (Metric.ball_mem_nhds _ e0) this))
end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs3668

namespace ProjectiveVarieties.CoreArithmeticNs3214
open CoreArithmeticNs3668 Classical in
theorem core_arithmetic_eq_lem_1020 : PolynomialRingsNs32 → IsTensorLiouvilleEqPred4 → IsContDetDerivEventuallyPred := fun C matrix_linear_eq_lem_6810 n Z X ψ Ω hψ h => by
  choose c c' f p hl hf he using h
  have o : IsPolynomialRingsEqPred4 ψ fun _ => 0 := ⟨hψ, fun z => ⟨_, _, p z, hl z, Eventually.of_forall fun y => by simp⟩⟩
  have D : ∀ z, ∀ᶠ x in 𝓝 z, PolynomialRingsNs280 ψ Ω (c z) (c' z) (f z) x := fun z => by
    filter_upwards [ArtinGaloisNs94.matrix_linear_eventually_of_cont_lem hψ (p z), ((c z).eventually_nhds _ (p z).2.2.1).1 (hf z), ((c z).eventually_nhds _ (p z).2.2.1).1 (he z)] with x a b e
    refine ⟨a, b, mul_right_cancel₀ (core_arithmetic_ne_zero_lem_178 C a.1 a.2.2.1) ?_⟩
    unfold detDef_4 at e
    rw [(c z).left_inv a.2.2.1] at e
    rw [mul_assoc, mul_comm (Ω x), e, mul_assoc, det_deriv_eq_lem_6 C o a]
    ring
  refine ⟨fun z => if ∀ᶠ x in 𝓝 z, (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ x)).det = 0 then 0 else f z (c z z) / (matrix_linear_eq_lem_128 (toP (c' z) (c' z (ψ z)))).det,
    ⟨hψ, fun z => ⟨_, _, p z, hl z, ?_⟩⟩, funext fun z => ?_⟩
  · have m := (p z).2.2.1
    by_cases t : ∀ᶠ x in 𝓝 z, (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ x)).det = 0
    · refine (ArtinGaloisNs94.matrix_linear_mem_lem_1368 (g := fun _ => (0 : ℂ)) m ?_).eventually_nhds.mono fun y e => (differentiableAt_const 0).congr_of_eventuallyEq e
      filter_upwards [t.eventually_nhds, (c z).open_source.mem_nhds m] with x a b
      rw [(c z).left_inv b, if_pos a, mul_zero]
    · refine ((ArtinGaloisNs94.matrix_linear_mem_lem_1368 (g := f z) m ?_).eventually_nhds.and (hf z)).mono fun y e => e.2.congr_of_eventuallyEq e.1
      have iff : ∀ x, Pair ψ (c z) (c' z) x → ((∀ᶠ x' in 𝓝 x, (matrix_linear_eq_lem_128 (matrix_det_prod_eq_lem ψ x')).det = 0) ↔
          ∀ᶠ x' in 𝓝 x, (matrix_linear_eq_lem_128 (fderiv ℝ (core_arithmetic_eq_lem_236 ψ (c z) (c' z)) (c z x'))).det = 0) := fun x a =>
        eventually_congr ((ArtinGaloisNs94.matrix_linear_eventually_of_cont_lem hψ a).mono fun x' b => by
          rw [← mul_eq_zero_iff_right (core_arithmetic_ne_zero_lem_178 C b.1 b.2.2.1), det_deriv_eq_lem_6 C o b, mul_eq_zero_iff_left (core_arithmetic_ne_zero_lem_178 C b.2.1 b.2.2.2)])
      have a : AnalyticAt ℂ (fun y => (matrix_linear_eq_lem_128 (fderiv ℝ (core_arithmetic_eq_lem_236 ψ (c z) (c' z)) y)).det) (c z z) :=
        matrix_linear_eq_lem_6810 n ℂ _ _ ((Eventually.eventually_nhds (hl z)).mono fun y e => ArtinGaloisNs94.diff_det_deriv_eq_lem C e)
      filter_upwards [sum_eq_of_matrix_lem_2 a m fun q => t ((iff z (p z)).2 q), (D z).eventually_nhds] with x b e
      have s := e.self_of_nhds.1
      have u := fun q => b s.2.2.1 ((iff x s).1 q)
      rw [(c z).left_inv s.2.2.1, if_neg u, ArtinGaloisNs94.cont_eventually_lem_24 s.2.2.1]
      exact matrix_linear_eq_of_mvpoly_poly_lem_8 C hψ e (D x) u
  · obtain ⟨a, -, e⟩ := (D z).self_of_nhds
    have := core_arithmetic_ne_zero_lem_178 C a.2.1 a.2.2.2
    refine mul_left_cancel₀ this (e.trans ?_)
    beta_reduce
    split_ifs with t
    · simp [t.self_of_nhds]
    · field_simp
end ProjectiveVarieties.CoreArithmeticNs3214
