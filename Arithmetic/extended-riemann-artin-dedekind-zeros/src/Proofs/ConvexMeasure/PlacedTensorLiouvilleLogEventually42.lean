module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1422Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableSuppIntegralPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1422
variable (ξ η : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (z z' : M.F)
theorem log_eventually_lem_42 {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : CoreArithmeticNs2430 M, dist ξ (c.convexMeasureDef_74 Λ f) ≤ ε ∧ dist η (c'.convexMeasureDef_74 Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((ConvexMeasureNs2050.convex_measure_le_lem_2268 ξ hε).and
    (ConvexMeasureNs2050.convex_measure_le_lem_2268 η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ => ⟨hf, c, c', hc, hc'⟩
theorem convex_measure_le_lem_100 (h : ξ.ConvexMeasureNs310) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : CoreArithmeticNs2430 M, dist ξ (c.convexMeasureDef_74 Λ f) ≤ ε ∧ c.matrix_linear_le_lem_12 / Λ.Q f ≤ ξ.matrix_linear_le_lem_12 + ε :=
  ((eventually_ge_atTop f₀).and (ConvexMeasureNs2050.convex_measure_le_lem_4216 h hε)).exists
theorem convex_measure_le_of_tendsto_lem_26 (x : ℕ → ConvexMeasureNs1422 Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.PolynomialRingsNs64 ≤ liminf (fun n => (x n).PolynomialRingsNs64) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le (h := (h.eventually (ConvexMeasureNs2050.convex_measure_eq_lem_1296 ξ d hd)).mono fun _ => le_of_lt)
theorem convex_measure_eq_lem_6362 : (ξ.convex_measure_eq_lem_120 s).schemes_curves_eq_lem_2 = ξ.schemes_curves_eq_lem_2 := FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ ξ
theorem convex_measure_eq_lem_4080 : norm_integral_eq_of_measurable_lem (ξ.convex_measure_eq_lem_120 s) = norm_integral_eq_of_measurable_lem ξ := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ ξ).2
theorem convex_measure_le_lem_1786 (a : ℝ≥0) : (a • ξ).convex_measure_eq_lem_120 s = a • ξ.convex_measure_eq_lem_120 s := FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ a ξ
theorem convex_measure_le_lem_186 : tensorLiouvilleDef_126 ξ η ≤ tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s) := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ ξ η).1
theorem core_arithmetic_le_lem_2512 : dist (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s) ≤ dist ξ η := by
  simpa [ConvexMeasureNs1422.convex_measure_eq_lem_120] using (FilteredRingGrading.convex_measure_eq_lem_5148 (ConvexMeasureNs1758.ev s) (ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s) (ConvexMeasureNs1758.convex_measure_eq_lem_468 s)).dist_le_mul ξ η
theorem tendsto_eq_lem_522 : Tendsto (fun s => tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s)) cofinite (𝓝 (tensorLiouvilleDef_126 ξ η)) :=
  FilteredRingGrading.tendsto_eq_lem_168 (fun s : OnePoint K => ConvexMeasureNs1758.ev (Λ := Λ) (M := M) s) ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 ConvexMeasureNs1758.convex_measure_eq_lem_468
    ConvexMeasureNs1758.tendsto_eq_lem_8 ξ η
theorem convex_measure_eq_lem_4980 (h : tensorLiouvilleDef_126 (ξ.convex_measure_eq_lem_120 s) (η.convex_measure_eq_lem_120 s) ≤ tensorLiouvilleDef_126 ξ η) : convex_measure_eq_lem_120 (ξ ⊞₂ η) s = ξ.convex_measure_eq_lem_120 s ⊞₂ η.convex_measure_eq_lem_120 s :=
  FilteredRingGrading.convex_measure_eq_lem_5756 _ _ _ ξ η (h.antisymm (convex_measure_le_lem_186 ξ η s))
theorem convex_measure_eq_lem_374 (h : ∀ s, ξ.convex_measure_eq_lem_120 s = η.convex_measure_eq_lem_120 s) : ξ = η :=
  FilteredRingGrading.ext (funext fun a => ConvexMeasureNs1758.ext fun s => congrArg (FilteredRingGrading.step · a) (h s))
theorem convex_measure_eq_lem_5472 : (IsAbelianHeightsLePred24 Λ z).convex_measure_eq_lem_120 s = z := FilteredRingGrading.ext (funext fun a => (FilteredRingGrading.convex_measure_eq_lem_466 _ _ _ _ a).trans rfl)
theorem convex_measure_eq_lem_4082 : tensorLiouvilleDef_126 (IsAbelianHeightsLePred24 Λ z) (IsAbelianHeightsLePred24 Λ z') = tensorLiouvilleDef_126 z z' := FilteredRingGrading.convex_measure_eq_lem_206 _ _ _ (fun a b => ConvexMeasureNs1758.convex_measure_eq_lem_7218 a b) z z'
theorem convex_measure_eq_zero_lem_714 (a : ℝ≥0) : IsAbelianHeightsLePred24 Λ (a • z) = a • IsAbelianHeightsLePred24 Λ z := FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ a z
theorem convex_measure_eq_zero_lem_86 : (IsAbelianHeightsLePred24 Λ z).PolynomialRingsNs64 = 0 :=
  (lintegral_congr fun a => ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 (z.step a)).trans lintegral_zero
end ConvexMeasureNs1422
namespace CoreArithmeticNs2430
variable (c c' : CoreArithmeticNs2430 M) (f : ℕ)
theorem convex_measure_eq_lem_1782 (s : OnePoint K) : (c.convexMeasureDef_74 Λ f).convex_measure_eq_lem_120 s = c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f s)) :=
  FilteredRingGrading.ext (funext fun a => (FilteredRingGrading.convex_measure_eq_lem_466 _ _ _ _ a).trans rfl)
theorem convex_measure_eq_lem_408 : tensorLiouvilleDef_126 (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) = c.convexMeasureDef_492 c' := by
  have inj : Function.Injective fun s : K => Λ.up f s := fun a b e => by
    simpa [ConvexMeasureNs412.abs_eq_lem_716] using congrArg (Λ.matrix_linear_exists_of_poly_lem f) e
  have lim := (ConvexMeasureNs1422.tendsto_eq_lem_522 (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f)).comp inj.tendsto_cofinite
  rw [CoreArithmeticNs2430.convexMeasureDef_492]
  refine (lim.congr fun s => ?_).limUnder_eq.symm
  simp [convex_measure_eq_lem_1782, ConvexMeasureNs412.abs_eq_lem_716]
  rfl
theorem convex_measure_eq_lem_1866 (s : OnePoint K) (z : M.F) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) = c.convex_measure_le_lem_46 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [ConvexMeasureNs412.Q, Λ.q_pos.ne']
  set g := matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s)
  have e : ∀ a, (c.step a).convex_measure_le_lem_46 g (Λ.Q f • z) = ConvexMeasureNs1758.convex_measure_le_lem_46 s z ((c.convexMeasureDef_74 Λ f).step
      a) * Λ.Q f := fun a => by
    simp [g, CoreArithmeticNs2430.convexMeasureDef_74, ConvexMeasureNs1758.convex_measure_eq_lem_1518, MatrixLinearNs1896.convexMeasureDef_384, hQ]
  have IsAbelianHeightsLePred24 : ∀ a S, c.step a = MatrixLinearNs1896.const S → (MatrixLinearNs1896.const S).convex_measure_le_lem_46 g (Λ.Q f • z) = Λ.Q f * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator
      S) z :=
    fun a S hS => by
      rw [← hS, e]
      simp [CoreArithmeticNs2430.convexMeasureDef_74, ConvexMeasureNs2050.convex_measure_eq_lem_7002 hS, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (IsAbelianHeightsLePred24 a₀ ⊤ h₀).trans (by rw [FilteredRingGrading.convex_measure_eq_lem_2104])
  have bot : (MatrixLinearNs1896.const ⊥ : MatrixLinearNs1896 M).convex_measure_le_lem_46 g (Λ.Q f • z) = 0 := by simp [IsAbelianHeightsLePred24 a₁ ⊥ h₁, FilteredRingGrading.convex_measure_eq_zero_lem_478]
  have eq : ∀ a, ConvexMeasureNs1758.convex_measure_le_lem_46 s z ((c.convexMeasureDef_74 Λ f).step a) - (if a ≤ 0 then ConvexMeasureNs1758.convex_measure_le_lem_46 s z (⊤ : ConvexMeasureNs1758 Λ M) else
      0) =
      ((c.step a).convex_measure_le_lem_46 g (Λ.Q f • z) - if a ≤ 0 then (MatrixLinearNs1896.const ⊤ : MatrixLinearNs1896 M).convex_measure_le_lem_46 g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a => by
      rw [e, top, ← ConvexMeasureNs1758.convex_measure_eq_lem_700, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_lem_2104]
      split_ifs <;> simp [sub_div, hQ]
  have int := (ConvexMeasureNs2050.integrable_supp_integral_eq_lem c (fun b => b.convex_measure_le_lem_46 g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [ConvexMeasureNs1422.convex_measure_le_lem_46, FilteredRingGrading.integral_le_of_integrable_lem_6 (int.congr (ae_of_all _ fun a => (eq a).symm)), CoreArithmeticNs2430.convex_measure_le_lem_46, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) => ?_)
  beta_reduce
  rw [eq, top, FilteredRingGrading.integral_le_lem_12]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
theorem convex_measure_le_lem_2638 : (c.convexMeasureDef_74 Λ f).ConvexMeasureNs310 ∧ (c.convexMeasureDef_74 Λ f).matrix_linear_le_lem_12 ≤ c.matrix_linear_le_lem_12 / Λ.Q f := by
  have le : (c.convexMeasureDef_74 Λ f).PolynomialRingsNs64 ≤ ENNReal.ofReal (c.matrix_linear_le_lem_12 / Λ.Q f) := by
    rw [CoreArithmeticNs2430.matrix_linear_le_lem_12, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((ConvexMeasureNs2050.integrable_mono_eq_lem
        c).div_const _)
      (ae_of_all _ fun a => div_nonneg (c.step a).tendsto_le_lem_40 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => ConvexMeasureNs1758.core_arithmetic_le_lem_900 f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a => (c.step a).tendsto_le_lem_40) (Λ.Q f).coe_nonneg) le⟩
end CoreArithmeticNs2430
end ConvexMeasureNs2026
end PlacedTensorLiouville
