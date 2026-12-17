import Proofs.Measure.MeasurableMeasureIntegral32
import Proofs.Matrix.MatrixDetLinearMapEq7
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero2
set_option autoImplicit false

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701
namespace AuxNs2062
variable {m n N : ℕ} {p : E n → E N} {τ : E m → E n} {q : E m → E N} {y : E m}

theorem aux_sym_216 (h : auxDef_8270 p (τ y)) (hq : AnalyticAt ℂ q y) (q0 : q y ≠ 0) (aux_sym_6077 : ContinuousAt τ y)
    (e : ∀ᶠ z in 𝓝 y, ∃ t : ℂ, q z = t • p (τ z)) :
    AnalyticAt ℂ τ y ∧ ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (aux_sym_8729.nz h)
  have c' : ContinuousAt (fun z => p (τ z) i) y := (continuous_apply i).continuousAt.comp (h.1.continuousAt.comp aux_sym_6077)
  obtain ⟨r, hr⟩ : ∃ r : E m → ℂ, r = fun z => q z i / p (τ z) i := ⟨_, rfl⟩
  have rc : ContinuousAt r y := hr ▸ ((continuous_apply i).continuousAt.comp hq.continuousAt).div c' hi
  have aux_sym_5656 : ∀ᶠ z in 𝓝 y, r z • p (τ z) = q z := by
    filter_upwards [e, c'.eventually_ne hi] with z ⟨t, ht⟩ n0
    have : r z = t := by
      rw [hr]
      show q z i / _ = t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ n0]
    rw [this]
    exact ht.symm
  have aux_sym_6612 : r y ≠ 0 := fun z => q0 (by rw [← aux_sym_5656.self_of_nhds, z, zero_smul])
  have a := aux_sym_8729.lift (F := fun u : ℂ × E n => u.1 • p u.2) (g := fun z => (r z, τ z))
    (analyticAt_fst.smul (h.1.comp_of_eq analyticAt_snd rfl)) ?_ (rc.prodMk aux_sym_6077) hq aux_sym_5656
  · exact ⟨analyticAt_snd.comp a, r, analyticAt_fst.comp a, (rc.eventually_ne aux_sym_6612).and (aux_sym_5656.mono fun _ => Eq.symm)⟩
  intro v aux_sym_6589
  have d := (hasFDerivAt_fst (𝕜 := ℂ) (p := (r y, τ y))).smul
    (HasFDerivAt.comp (r y, τ y) (f := Prod.snd) h.1.differentiableAt.hasFDerivAt hasFDerivAt_snd)
  have := h.2 v.1 (r y • v.2) (by
    rw [map_smul, add_comm]
    exact (congrArg (· v) d.fderiv).symm.trans aux_sym_6589)
  exact Prod.ext this.1 ((smul_eq_zero.1 this.2).resolve_left aux_sym_6612)

open aux_sym_2679 in
theorem aux_decl_380 (h : auxDef_8270 p (τ y)) (hq : AnalyticAt ℂ q y) (hτ : AnalyticAt ℂ τ y)
    (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) :
    AnalyticAt ℂ (fun z => aux_decl_538 p (fun _ => q z) (τ z)) y := by
  have hp : AnalyticAt ℂ (fun z => p (τ z)) y := h.1.comp hτ
  let M : E m → aux_sym_5046 n := fun z => Matrix.of fun j l => AuxStruct153 (p (τ y)) (p (τ z)) (aux_decl_36 p (τ y) l) (aux_decl_36 p (τ z) j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j =>
    complex_of_analytic_lem hp (nz h) (f := fun z => aux_decl_36 p (τ z) i) ((complex_analytic_lem_119 h.1 i).comp hτ) _
  have d : (M y).det ≠ 0 := aux_decl_179 h
  have a : ContDiffAt ℂ ω (fun z => (fun l => AuxStruct153 (p (τ y)) (p (τ z)) (aux_decl_36 p (τ y) l) (q z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (of_det_lem_27 hM d (b := fun z l => AuxStruct153 (p (τ y)) (p (τ z)) (aux_decl_36 p (τ y) l) (q z)) fun l => complex_of_analytic_lem hp (nz h) hq _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, hτ.continuousAt.eventually (aux_sym_2679.ev h), (det_lem_42 hM).continuousAt.eventually_ne d,
    (complex_of_analytic_lem_2 (p (τ y)) hp).continuousAt.eventually_ne (aux_lt_lem_302 (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((aux_sym_10539 d _ u).2 (funext fun l => ?_)).trans ((aux_sym_10539 (aux_decl_179 i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact sum_eq_of_complex_lem_23 r _ _ c u
  · show complexDef_530 (p (τ z)) (q z) _ = _
    rw [e]
    exact sum_eq_of_complex_lem_23 (aux_lt_lem_302 (nz i)).ne' _ _ c u

end AuxNs2062

theorem aux_lem_4621 : complexAnalyticDerivDef_6 → complexDef_582 → complexAnalyticDerivDef_7 := fun _ _ _ _ _ _ _ _ _ h hq =>
  ⟨fun aux_sym_6077 q0 e => AuxNs2062.aux_sym_216 h hq q0 aux_sym_6077 (((hq.continuousAt.eventually_ne q0).and e).mono fun _ a => aux_sym_8729.aux_lem_538 a.1 a.2),
    AuxNs2062.aux_decl_380 h hq⟩

end aux_sym_7646.aux_sym_8701
