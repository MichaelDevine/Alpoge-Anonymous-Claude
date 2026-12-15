import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace PolynomialRingsNs360.P.ComplexAnalyticNs84

open PolynomialRingsNs360.P

theorem complex_analytic_eq_lem_448 (e e' : ℕ+) (f : CoreArithmeticNs16) : matrix_linear_ne_zero_lem_412 e (matrix_linear_ne_zero_lem_412 e' f) = matrix_linear_ne_zero_lem_412 (e * e') f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ (e' : ℕ)) ∘ fun t : ℂ => t ^ (e : ℕ) : ℂ → ℂ) : MatrixLinearNs1222) =
    ((g ∘ fun t : ℂ => t ^ ((e * e' : ℕ+) : ℕ) : ℂ → ℂ) : MatrixLinearNs1222)
  congr 1
  funext t
  simp only [Function.comp, PNat.mul_coe, ← pow_mul]

theorem complex_analytic_eventually_lem_30 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
  hh.continuousAt.eventually_ne h0

noncomputable def mk (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) : CoreArithmeticNs16 := ⟨(h : MatrixLinearNs1222), h, hh, rfl⟩

theorem complex_analytic_exists_lem_104 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) : IsUnit (mk h hh) := by
  refine isUnit_iff_exists_inv.mpr ⟨mk h⁻¹ (hh.inv h0), ?_⟩
  apply Subtype.ext
  show ((h * h⁻¹ : ℂ → ℂ) : MatrixLinearNs1222) = ((fun _ => (1 : ℂ) : ℂ → ℂ) : MatrixLinearNs1222)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [complex_analytic_eventually_lem_30 hh h0] with z hz
  simp [hz]

theorem mvpolyPolyDef_6 (f : CoreArithmeticNs16) (hf : f ≠ 0) : ∃ (k : ℕ) (u : CoreArithmeticNs16), IsUnit u ∧ f = tendstoDef_4 ^ k * u := by
  obtain ⟨_, g, hg, rfl⟩ := f
  cases h_step_hyp_30152 : analyticOrderAt g 0 with
  | top =>
    exact absurd (Subtype.ext (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp h_step_hyp_30152))) hf
  | coe n =>
    obtain ⟨h, hh, h0, hfac⟩ := hg.analyticOrderAt_eq_natCast.mp h_step_hyp_30152
    refine ⟨n, mk h hh, complex_analytic_exists_lem_104 hh h0, ?_⟩
    apply Subtype.ext
    show ((g : ℂ → ℂ) : MatrixLinearNs1222) = ((fun t : ℂ => t : ℂ → ℂ) : MatrixLinearNs1222) ^ n * (h : MatrixLinearNs1222)
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hfac] with z hz
    simp [hz]

theorem complex_analytic_eq_lem_308 (u : CoreArithmeticNs16) (hu : IsUnit u) : ∃ g : CoreArithmeticNs16, (u : MatrixLinearNs1222) = Germ.map Complex.exp (g : MatrixLinearNs1222) := by
  obtain ⟨_, h, hh, rfl⟩ := u
  have h0 : h 0 ≠ 0 := (hu.map ev).ne_zero
  set c := Complex.log (h 0)
  have ha : AnalyticAt ℂ (fun t => c + Complex.log (h t / h 0)) 0 := by
    refine analyticAt_const.add ?_
    refine (analyticAt_clog ?_).comp (hh.div_const)
    simp [h0, Complex.one_mem_slitPlane]
  refine ⟨mk _ ha, ?_⟩
  show ((h : ℂ → ℂ) : MatrixLinearNs1222) = ((Complex.exp ∘ fun t => c + Complex.log (h t / h 0) : ℂ → ℂ) : MatrixLinearNs1222)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [complex_analytic_eventually_lem_30 hh h0] with z hz
  simp only [Function.comp, Complex.exp_add, c, Complex.exp_log h0,
    Complex.exp_log (div_ne_zero hz h0)]
  field_simp

instance h_step_hyp_11510 : Nontrivial CoreArithmeticNs16 := ⟨⟨tendstoDef_4, 0, combinatorics_graph_ne_zero_lem_342⟩⟩

instance h_step_hyp_28396 : NoZeroDivisors CoreArithmeticNs16 := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : MatrixLinearNs1222) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : MatrixLinearNs1222) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero matrix_linear_eq_lem_13028 hz2 hz3

end PolynomialRingsNs360.P.ComplexAnalyticNs84

namespace PolynomialRingsNs360.P

theorem complex_analytic_eq_lem_450 : CoreArithmeticNs20 :=
  ⟨ComplexAnalyticNs84.complex_analytic_eq_lem_448, ComplexAnalyticNs84.mvpolyPolyDef_6, ComplexAnalyticNs84.complex_analytic_eq_lem_308,
    NoZeroDivisors.to_isDomain CoreArithmeticNs16⟩

end PolynomialRingsNs360.P
