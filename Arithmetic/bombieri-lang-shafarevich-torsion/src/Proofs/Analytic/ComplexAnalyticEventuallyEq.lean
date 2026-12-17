import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace aux_sym_1422.P.AuxNs3087

open aux_sym_1422.P

theorem aux_eq_lem_7216 (e e' : ℕ+) (f : AuxStruct4) : aux_sym_5212 e (aux_sym_5212 e' f) = aux_sym_5212 (e * e') f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ (e' : ℕ)) ∘ fun t : ℂ => t ^ (e : ℕ) : ℂ → ℂ) : aux_sym_4746) =
    ((g ∘ fun t : ℂ => t ^ ((e * e' : ℕ+) : ℕ) : ℂ → ℂ) : aux_sym_4746)
  congr 1
  funext t
  simp only [Function.comp, PNat.mul_coe, ← pow_mul]

theorem complex_eventually_ne_zero_of_analytic_lem_3 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
  hh.continuousAt.eventually_ne h0

noncomputable def mk (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) : AuxStruct4 := ⟨(h : aux_sym_4746), h, hh, rfl⟩

theorem of_complex_analytic_lem_18 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) : IsUnit (mk h hh) := by
  refine isUnit_iff_exists_inv.mpr ⟨mk h⁻¹ (hh.inv h0), ?_⟩
  apply Subtype.ext
  show ((h * h⁻¹ : ℂ → ℂ) : aux_sym_4746) = ((fun _ => (1 : ℂ) : ℂ → ℂ) : aux_sym_4746)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [complex_eventually_ne_zero_of_analytic_lem_3 hh h0] with z hz
  simp [hz]

theorem aux_sym_37 (f : AuxStruct4) (hf : f ≠ 0) : ∃ (k : ℕ) (u : AuxStruct4), IsUnit u ∧ f = aux_sym_987 ^ k * u := by
  obtain ⟨_, g, hg, rfl⟩ := f
  cases h_step_26621 : analyticOrderAt g 0 with
  | top =>
    exact absurd (Subtype.ext (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp h_step_26621))) hf
  | coe n =>
    obtain ⟨h, hh, h0, hfac⟩ := hg.analyticOrderAt_eq_natCast.mp h_step_26621
    refine ⟨n, mk h hh, of_complex_analytic_lem_18 hh h0, ?_⟩
    apply Subtype.ext
    show ((g : ℂ → ℂ) : aux_sym_4746) = ((fun t : ℂ => t : ℂ → ℂ) : aux_sym_4746) ^ n * (h : aux_sym_4746)
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hfac] with z hz
    simp [hz]

theorem complex_exp_eq_lem_14 (u : AuxStruct4) (hu : IsUnit u) : ∃ g : AuxStruct4, (u : aux_sym_4746) = Germ.map Complex.exp (g : aux_sym_4746) := by
  obtain ⟨_, h, hh, rfl⟩ := u
  have h0 : h 0 ≠ 0 := (hu.map ev).ne_zero
  set c := Complex.log (h 0)
  have ha : AnalyticAt ℂ (fun t => c + Complex.log (h t / h 0)) 0 := by
    refine analyticAt_const.add ?_
    refine (analyticAt_clog ?_).comp (hh.div_const)
    simp [h0, Complex.one_mem_slitPlane]
  refine ⟨mk _ ha, ?_⟩
  show ((h : ℂ → ℂ) : aux_sym_4746) = ((Complex.exp ∘ fun t => c + Complex.log (h t / h 0) : ℂ → ℂ) : aux_sym_4746)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [complex_eventually_ne_zero_of_analytic_lem_3 hh h0] with z hz
  simp only [Function.comp, Complex.exp_add, c, Complex.exp_log h0,
    Complex.exp_log (div_ne_zero hz h0)]
  field_simp

instance h_step_10111 : Nontrivial AuxStruct4 := ⟨⟨aux_sym_987, 0, aux_ne_zero_lem_810⟩⟩

instance h_step_25105 : NoZeroDivisors AuxStruct4 := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : aux_sym_4746) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : aux_sym_4746) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, aux_sym_10234, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero aux_sym_10234 hz2 hz3

end aux_sym_1422.P.AuxNs3087

namespace aux_sym_1422.P

theorem aux_lem_14565 : AuxNs49 :=
  ⟨AuxNs3087.aux_eq_lem_7216, AuxNs3087.aux_sym_37, AuxNs3087.complex_exp_eq_lem_14,
    NoZeroDivisors.to_isDomain AuxStruct4⟩

end aux_sym_1422.P
