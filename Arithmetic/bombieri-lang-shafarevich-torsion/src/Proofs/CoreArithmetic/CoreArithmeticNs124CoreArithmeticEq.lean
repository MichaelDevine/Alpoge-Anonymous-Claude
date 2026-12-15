import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs124
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)
theorem core_arithmetic_eq_lem_16168 : ContDiff ℝ ∞ (norm_sum_le_lem : (E n →L[ℝ] E n) → _) :=
  (contDiff_id.add (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)
theorem term (ζ : E n →L[ℝ] ℂ) (a : V →L[ℂ] V) : ContDiff ℝ ∞ fun X : E n →L[ℝ] E n => G.e (ζ ∘L norm_sum_le_lem X) * a :=
  ((G.e.contDiff.mul (contDiff_const (c := a))).restrict_scalars ℝ).comp (contDiff_const.clm_comp core_arithmetic_eq_lem_16168)
theorem core_arithmetic_eq_lem_3490 : ContDiff ℝ ∞ G.sumDef_80 := ContDiff.sum fun _ _ => term G _ _
theorem core_arithmetic_eq_lem_25632 : ContDiff ℝ ∞ G.sumDef_116 := (ContDiff.sum fun _ _ => term G _ _).neg
theorem deriv_eq_lem_28 : ContDiff ℝ ∞ G.core_arithmetic_iff_lem_206 :=
  (G.i.contDiff.sub ((G.i.contDiff.comp (contDiff_id.const_smul Complex.I)).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
theorem deriv_eq_lem_6 {W : E n → E n} {y : E n} (h : ContDiffAt ℝ ∞ W y) : ContDiffAt ℝ ∞ (fderiv ℝ W) y := h.fderiv_right (by simp)
theorem core_arithmetic_eq_lem_9230 {X Y : E n →L[ℝ] E n} (h : norm_sum_le_lem X = norm_sum_le_lem Y) : G.sumDef_80 X = G.sumDef_80 Y ∧ G.sumDef_116 X = G.sumDef_116 Y := by
  unfold ConvexMeasureNs1070.sumDef_80 ConvexMeasureNs1070.sumDef_116
  rw [h]
  exact ⟨rfl, rfl⟩
theorem deriv_eq_lem_580 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.matrixLinearDef_544 f y = G.matrixLinearDef_544 f' y := by
  unfold ConvexMeasureNs1070.matrixLinearDef_544 polynomialRingsDef_2
  rw [h.fderiv_eq]
end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs124
