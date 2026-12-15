import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.ComplexAnalytic.ComplexAnalyticNs84ComplexAnalyticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polynomial
open scoped ContDiff

namespace PolynomialRingsNs360.P.ComplexAnalyticNs84

open PolynomialRingsNs360.P

theorem cont_prop_lem_66 {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_ <;>
  · apply ContinuousLinearMap.ext_ring
    simp [hc]

theorem core_arithmetic_eq_of_poly_lem (F : Polynomial CoreArithmeticNs16) (sumDef_200 : ℂ) (hF : (F.map ev).rootMultiplicity sumDef_200 = 1) :
    ∃ y : CoreArithmeticNs16, ev y = sumDef_200 ∧ F.IsRoot y := by
  set p := F.map ev with h_step_hyp_13888
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hF
    exact absurd hF (by norm_num)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : p.IsRoot sumDef_200 := (rootMultiplicity_pos hp0).mp (by omega)
  have diff_deriv_eq_lem_12 : (derivative p).eval sumDef_200 ≠ 0 := fun h => by
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨witt_subspace_prop_of_mvpoly_poly_lem_138, h⟩
    omega
  choose g hg constantH using fun j => (F.coeff j).2
  set d := F.natDegree
  set G : ℂ × ℂ → ℂ := fun v => ∑ j ∈ Finset.range (d + 1), g j v.1 * v.2 ^ j with h_step_hyp_17858
  have h_le_hyp_4510 : AnalyticAt ℂ G (0, sumDef_200) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := ((0 : ℂ), sumDef_200))
      (f := fun j (v : ℂ × ℂ) => g j v.1 * v.2 ^ j) (Finset.range (d + 1))
      (fun j _ => by
        have hfst : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) ((0 : ℂ), sumDef_200) := analyticAt_fst
        exact ((hg j).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j))
    convert h using 1
    funext v
    simp [G, Finset.sum_apply]
  have h_step_hyp_15664 : ∀ j, g j 0 = ev (F.coeff j) := fun j => by
    have core_arithmetic_eq_lem_15176 : ev (F.coeff j) = Germ.valueRingHom ((F.coeff j : CoreArithmeticNs16) : MatrixLinearNs1222) := rfl
    rw [core_arithmetic_eq_lem_15176, ← constantH j]
    rfl
  have h_ne_zero_hyp_1506 : ∀ y, G (0, y) = p.eval y := by
    intro y
    rw [eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, h_step_hyp_15664 j]
  have h_eq_hyp_7670 : HasFDerivAt G (fderiv ℂ G (0, sumDef_200)) (0, sumDef_200) := h_le_hyp_4510.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (0, y))
      (fderiv ℂ G (0, sumDef_200) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) sumDef_200 :=
    h_eq_hyp_7670.comp sumDef_200 (hasFDerivAt_prodMk_right (0 : ℂ) sumDef_200)
  have hpd : HasFDerivAt (fun y => G (0, y))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((derivative p).eval sumDef_200)) sumDef_200 := by
    have h_eq_hyp_9734 : (fun y => G (0, y)) = fun y => p.eval y := funext h_ne_zero_hyp_1506
    rw [h_eq_hyp_9734]
    exact (p.hasDerivAt sumDef_200).hasFDerivAt
  have hinv : (fderiv ℂ G (0, sumDef_200) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hcomp.unique hpd]
    exact cont_prop_lem_66 diff_deriv_eq_lem_12
  have hc : ContDiffAt ℂ ω G (0, sumDef_200) := h_le_hyp_4510.contDiffAt
  have suppCoeffSumDef_2 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction suppCoeffSumDef_2 hinv
  have h_step_hyp_18654 : AnalyticAt ℂ ψ 0 := (hc.contDiffAt_implicitFunction suppCoeffSumDef_2 hinv).analyticAt
  have h_ne_zero_hyp_1598 : ψ 0 = sumDef_200 := hc.implicitFunction_apply_self suppCoeffSumDef_2 hinv
  have h_eventually_hyp_86 : ∀ᶠ x in 𝓝 (0 : ℂ), G (x, ψ x) = G (0, sumDef_200) :=
    hc.eventually_apply_implicitFunction suppCoeffSumDef_2 hinv
  have h_step_hyp_8710 : G (0, sumDef_200) = 0 := by rw [h_ne_zero_hyp_1506]; exact witt_subspace_prop_of_mvpoly_poly_lem_138
  refine ⟨mk ψ h_step_hyp_18654, h_ne_zero_hyp_1598, ?_⟩
  have key : ((fun x => G (x, ψ x) : ℂ → ℂ) : MatrixLinearNs1222) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [h_eventually_hyp_86] with x hx
    rw [hx, h_step_hyp_8710]
  have matrix_linear_eq_lem_5150 : ((fun x => G (x, ψ x) : ℂ → ℂ) : MatrixLinearNs1222) =
      ∑ j ∈ Finset.range (d + 1), ((g j : ℂ → ℂ) : MatrixLinearNs1222) * ((ψ : ℂ → ℂ) : MatrixLinearNs1222) ^ j := by
    have h := map_sum (Germ.coeRingHom (𝓝 (0 : ℂ))) (fun j => g j * ψ ^ j) (Finset.range (d + 1))
    simp only [map_mul, map_pow] at h
    refine Eq.trans ?_ h
    show ((fun x => G (x, ψ x) : ℂ → ℂ) : MatrixLinearNs1222) = (((∑ j ∈ Finset.range (d + 1), g j * ψ ^ j) : ℂ → ℂ) : MatrixLinearNs1222)
    congr 1
    funext x
    simp [G, Finset.sum_apply]
  show eval (mk ψ h_step_hyp_18654) F = 0
  rw [eval_eq_sum_range]
  apply Subtype.ext
  show CoreArithmeticNs16.subtype (∑ j ∈ Finset.range (d + 1), F.coeff j * mk ψ h_step_hyp_18654 ^ j) = CoreArithmeticNs16.subtype 0
  rw [map_sum, map_zero, ← key, matrix_linear_eq_lem_5150]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, constantH j]
  rfl

end PolynomialRingsNs360.P.ComplexAnalyticNs84

namespace PolynomialRingsNs360.P

theorem core_arithmetic_eq_lem_10318 : PolynomialRingsNs244 := ComplexAnalyticNs84.core_arithmetic_eq_of_poly_lem

end PolynomialRingsNs360.P
