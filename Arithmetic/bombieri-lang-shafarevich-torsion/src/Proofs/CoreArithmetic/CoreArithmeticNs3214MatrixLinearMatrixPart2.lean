import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.MatrixLinear.MatrixLinearNs766CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs3214PolynomialRingsExists
set_option autoImplicit false

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs1150
variable {m n N : ℕ} {p : E n → E N} {τ : E m → E n} {q : E m → E N} {y : E m}

theorem matrix_linear_prop_of_matrix_lem (h : IsDerivEqZeroPred8 p (τ y)) (hq : AnalyticAt ℂ q y) (q0 : q y ≠ 0) (prod_eq_of_matrix_sum_lem : ContinuousAt τ y)
    (e : ∀ᶠ z in 𝓝 y, ∃ t : ℂ, q z = t • p (τ z)) :
    AnalyticAt ℂ τ y ∧ ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (PolynomialRingsNs1846.nz h)
  have c' : ContinuousAt (fun z => p (τ z) i) y := (continuous_apply i).continuousAt.comp (h.1.continuousAt.comp prod_eq_of_matrix_sum_lem)
  obtain ⟨r, hr⟩ : ∃ r : E m → ℂ, r = fun z => q z i / p (τ z) i := ⟨_, rfl⟩
  have rc : ContinuousAt r y := hr ▸ ((continuous_apply i).continuousAt.comp hq.continuousAt).div c' hi
  have coreArithmeticDef_1504 : ∀ᶠ z in 𝓝 y, r z • p (τ z) = q z := by
    filter_upwards [e, c'.eventually_ne hi] with z ⟨t, ht⟩ n0
    have : r z = t := by
      rw [hr]
      show q z i / _ = t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ n0]
    rw [this]
    exact ht.symm
  have abelianHeightsDef_526 : r y ≠ 0 := fun z => q0 (by rw [← coreArithmeticDef_1504.self_of_nhds, z, zero_smul])
  have a := PolynomialRingsNs1846.lift (F := fun u : ℂ × E n => u.1 • p u.2) (g := fun z => (r z, τ z))
    (analyticAt_fst.smul (h.1.comp_of_eq analyticAt_snd rfl)) ?_ (rc.prodMk prod_eq_of_matrix_sum_lem) hq coreArithmeticDef_1504
  · exact ⟨analyticAt_snd.comp a, r, analyticAt_fst.comp a, (rc.eventually_ne abelianHeightsDef_526).and (coreArithmeticDef_1504.mono fun _ => Eq.symm)⟩
  intro v core_arithmetic_eq_lem_15176
  have d := (hasFDerivAt_fst (𝕜 := ℂ) (p := (r y, τ y))).smul
    (HasFDerivAt.comp (r y, τ y) (f := Prod.snd) h.1.differentiableAt.hasFDerivAt hasFDerivAt_snd)
  have := h.2 v.1 (r y • v.2) (by
    rw [map_smul, add_comm]
    exact (congrArg (· v) d.fderiv).symm.trans core_arithmetic_eq_lem_15176)
  exact Prod.ext this.1 ((smul_eq_zero.1 this.2).resolve_left abelianHeightsDef_526)

open MatrixLinearNs766 in
theorem deriv_sum_eq_zero_lem (h : IsDerivEqZeroPred8 p (τ y)) (hq : AnalyticAt ℂ q y) (hτ : AnalyticAt ℂ τ y)
    (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) :
    AnalyticAt ℂ (fun z => tensorLiouvilleDef_46 p (fun _ => q z) (τ z)) y := by
  have hp : AnalyticAt ℂ (fun z => p (τ z)) y := h.1.comp hτ
  let M : E m → CoreArithmeticNs1920 n := fun z => Matrix.of fun j l => ArtinGaloisNs1316 (p (τ y)) (p (τ z)) (derivDef p (τ y) l) (derivDef p (τ z) j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j =>
    matrix_linear_eq_lem_4002 hp (nz h) (f := fun z => derivDef p (τ z) i) ((cont_deriv_ne_zero_lem h.1 i).comp hτ) _
  have d : (M y).det ≠ 0 := matrix_det_sum_eq_lem h
  have a : ContDiffAt ℂ ω (fun z => (fun l => ArtinGaloisNs1316 (p (τ y)) (p (τ z)) (derivDef p (τ y) l) (q z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (matrix_linear_eq_of_det_lem_88 hM d (b := fun z l => ArtinGaloisNs1316 (p (τ y)) (p (τ z)) (derivDef p (τ y) l) (q z)) fun l => matrix_linear_eq_lem_4002 hp (nz h) hq _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, hτ.continuousAt.eventually (MatrixLinearNs766.ev h), (det_ne_zero_lem_122 hM).continuousAt.eventually_ne d,
    (matrix_linear_eq_lem_8460 (p (τ y)) hp).continuousAt.eventually_ne (matrix_linear_lt_lem_110 (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((polynomial_rings_eq_lem_7108 d _ u).2 (funext fun l => ?_)).trans ((polynomial_rings_eq_lem_7108 (matrix_det_sum_eq_lem i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact sum_eq_lem_712 r _ _ c u
  · show tensorLiouvilleDef_162 (p (τ z)) (q z) _ = _
    rw [e]
    exact sum_eq_lem_712 (matrix_linear_lt_lem_110 (nz i)).ne' _ _ c u

end CoreArithmeticNs1150

theorem core_arithmetic_eq_lem_3538 : IsDerivSumIffPred2 → IsMvpolyPolyCompactIffPred → IsContDerivEventuallyPred := fun _ _ _ _ _ _ _ _ _ h hq =>
  ⟨fun prod_eq_of_matrix_sum_lem q0 e => CoreArithmeticNs1150.matrix_linear_prop_of_matrix_lem h hq q0 prod_eq_of_matrix_sum_lem (((hq.continuousAt.eventually_ne q0).and e).mono fun _ a => PolynomialRingsNs1846.polynomial_rings_eq_lem_86 a.1 a.2),
    CoreArithmeticNs1150.deriv_sum_eq_zero_lem h hq⟩

end ProjectiveVarieties.CoreArithmeticNs3214
