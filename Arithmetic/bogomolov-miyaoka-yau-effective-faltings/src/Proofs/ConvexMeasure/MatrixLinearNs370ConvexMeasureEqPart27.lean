module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsZmod4
import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod166
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1730
variable [IsAlgClosed K] (hM : M.mass_2 = 1) (X : ConvexMeasureNs34 a)
include hM
theorem convex_measure_eq_lem_4922 {ε : ℝ} (hε : 0 < ε) : ∃ j₀ h_step_hyp_9558, ∀ j ≥ j₀, ∀ ϱ ≥ h_step_hyp_9558, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : TensorLiouvilleUltraNs X ε, Φ.H = X.convexMeasureDef_802 j θ ϱ ∧ (∀ Z, Φ.MatrixLinearProductsNs 0 Z) ∧ (∀ Y, Φ.ConvexMeasureNs106 ε Y) ∧ Φ.CoreArithmeticNs50 0 := by
  have hS := convex_measure_eq_zero_lem_728 X.convexMeasureDef_654
  obtain ⟨η, h_lt_hyp_2144, h_lt_hyp_194, hη⟩ := ((convex_measure_eventually_of_cont_lem (E := fun η => 4 * (p + 1) * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654)
    (by fun_prop) (by simp) hε).and ((convex_measure_eventually_of_cont_lem (E := fun η =>
      (p + 1) * (2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654) + p * (2 * η * norm_integral_eq_of_measurable_lem (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + p * norm_integral_eq_of_measurable_lem (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have h_eq_hyp_9484 : 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have IsConvexMeasureLePred64 : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, prop_fld_236⟩ := eventually_atTop.1 (IsConvexMeasureLePred64.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨h_step_hyp_9558, h_step_hyp_61716⟩ :=
    eventually_atTop.1 ((FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, h_step_hyp_9558, fun j hj ϱ h_lt_hyp_82 θ hθ => ?_⟩
  have coreArithmeticDef_826 := convex_measure_prop_lem_1804 hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).convex_measure_le_lem_8 ϱ) + 2 / p ^ j ≤ η := by linarith [prop_fld_236 j hj, h_step_hyp_61716 ϱ h_lt_hyp_82]
  have h : ConvexMeasureNs1206 X j (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) η := ⟨coreArithmeticDef_826.inv, coreArithmeticDef_826.polynomial_rings_prop_lem_2038, coreArithmeticDef_826.sum_ne_zero_of_abs_lem.trans le, coreArithmeticDef_826.mvpoly_poly_val_iff_lem_2.trans le⟩
  refine ⟨{ H := coreArithmeticDef_210 X j (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ)
            prop_fld_2368 := fun g _ => h.convex_measure_eq_lem_516 g
            convex_measure_ne_zero_lem_106 := fun _ v hr => convex_measure_eq_of_zmod_lem_520 X j _ hr v
            tail := fun A => by rw [convex_measure_eq_lem_5794]; linarith
            norm := by rw [convex_measure_eq_zero_lem_1024, sub_self, abs_zero]; exact hε.le
            mean := by rw [convex_measure_eq_zero_lem_958, abs_zero]; exact hε.le
            abs_le_lem_984 := fun i hi => (h.abs_le_lem_984 i hi).trans h_eq_hyp_9484
            abs_le_fld := h.abs_le_lem_1332.trans h_eq_hyp_9484
            CombinatoricsGraphNs350 := h.CombinatoricsGraphNs350.trans (add_le_add le_rfl h_lt_hyp_194) }, rfl, fun Z IsConvexMeasureExistsPred82 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.nat_deg_exists_lem_2 IsConvexMeasureExistsPred82
  · refine (h.polynomialRingsDef_42 hY).trans (add_le_add le_rfl (h_lt_hyp_2144.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (convex_measure_eq_zero_lem_728 _)))
  · simpa using convex_measure_prop_lem_1796 X j θ ϱ φ (hφ Unit) hn hk
theorem convex_measure_eq_lem_6286 (j θ ϱ) : X.convexMeasureDef_802 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (zmodDef_148 X.convex_measure_eq_lem_6218).convexMeasureDef_436 j (0 : K) (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) := by
  have keep := convex_measure_eq_lem_7134 j (0 : K) X.matrix_linear_ne_zero_lem_712 (fun s => (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1)
    (convex_measure_eq_lem_3668 (p := p) X.matrix_linear_eq_lem_3368 j θ ϱ (convex_measure_eq_lem_1374 X)) (convex_measure_eq_lem_3668 X.matrix_linear_eq_lem_3368 j θ ϱ (convex_measure_eq_lem_866 X)) (1 / 2)
  simp only [(X.matrix_linear_eq_lem_5148 _).1, mul_one_div] at keep
  rw [convexMeasureDef_802, zmod_eq_lem_36, keep]
theorem convex_measure_eq_lem_2188 (h : FilteredRingGrading.ConvexMeasureShiftNs (X.h 1) (X.f 1)) (j θ ϱ) :
    a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.convexMeasureDef_802 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.det_sum_exists_lem.V') =
      (zmodDef_148 X.convex_measure_eq_lem_6218).convexMeasureDef_436 j (0 : K) (convexMeasureDef_230 p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := zmod_eq_lem_928 (p := p) (neg_ne_zero.2 one_ne_zero)
  have matrix_linear_eq_lem_3368 := (convex_measure_eq_lem_2072 (a.hom (primeDef_232 p 0 1)) (a.matrixLinearDef_900 _ Unit)).2 X.det_sum_exists_lem.matrix_linear_eq_lem_3368
  have cells := convex_measure_eq_lem_806 (p := p) X.det_sum_exists_lem.matrix_linear_eq_lem_3368 j θ ϱ _ _ matrix_linear_eq_lem_3368
  have hf : a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.f 0) = X.h 1 := by rw [convex_measure_eq_lem_1302, zmod_ne_zero_lem_76, Equiv.swap_apply_left]
  have hh : a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.h 0) = X.f 1 := by rw [convex_measure_eq_lem_6280, convex_measure_eq_lem_3572, Equiv.swap_apply_left]
  rw [convex_measure_eq_lem_4978 (p := p) matrix_linear_eq_lem_3368 h hf hh] at cells
  have matrix_linear_mem_lem_2650 : (fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 (a.hom (primeDef_232 p 0 1)) (a.matrixLinearDef_900 _ Unit) (X.det_sum_exists_lem.convex_measure_eq_lem_6218 s)) = fun s => X.convex_measure_eq_lem_6218 (γ • s) :=
    funext (convex_measure_eq_of_zmod_lem_60 X h₁ h₂)
  rw [convex_measure_eq_lem_6286 hM, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_6302 _ _ _ _ _ _ _ cells.1 cells.2, matrix_linear_mem_lem_2650, ← zmod_eq_lem_362 (p := p), convex_measure_eq_of_zmod_lem_82,
    h₂, mul_zero]
theorem TensorLiouvilleUltraNs.deriv_exists_of_mvpoly_poly_lem_14 {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : TensorLiouvilleUltraNs X η) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M),
    (∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) c.z = c.z ∧ a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) c.z' = c.z') →
    (∀ i ≤ 1, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.f i) ∧ FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.h i)) →
    ∃ Φ' : TensorLiouvilleUltraNs X ε, (∀ v, Φ'.H v = c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H v)) ∧ ∀ δ, Φ.CoreArithmeticNs50 δ → Φ'.CoreArithmeticNs50 δ := by
  obtain ⟨η, h_lt_hyp_2144, h_lt_hyp_194, hη⟩ := ((convex_measure_eventually_of_cont_lem (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((convex_measure_eventually_of_cont_lem (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + norm_integral_eq_of_measurable_lem (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv polynomial_rings_prop_lem_2038 => ?_⟩
  have h : ConvexMeasureNs28 X c := ⟨inv, polynomial_rings_prop_lem_2038⟩
  have tail (A : ℝ≥0) : dist (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀) ((c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀).convex_measure_le_lem_8 A) = dist Φ.H₀ (Φ.H₀.convex_measure_le_lem_8 A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, FilteredRingGrading.measurable_abs_integral_le_lem_2, FilteredRingGrading.measurable_abs_integral_le_lem_2, convex_measure_le_lem_2300]
  refine ⟨{ H := fun v => c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H v)
            prop_fld_2368 := fun g v core_arithmetic_eq_lem_15176 => by rw [h.convex_measure_eq_lem_1516, Φ.prop_fld_2368 g v core_arithmetic_eq_lem_15176]
            convex_measure_ne_zero_lem_106 := fun r v hr => by rw [Φ.convex_measure_ne_zero_lem_106 r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [convex_measure_eq_lem_2442]; exact Φ.norm.trans le
            mean := by rw [convex_measure_eq_lem_2596]; exact Φ.mean.trans le
            abs_le_lem_984 := fun i hi => (h.abs_le_lem_984 Φ i hi).trans le
            abs_le_fld := (h.abs_le_lem_1332 Φ).trans h_lt_hyp_2144
            CombinatoricsGraphNs350 := (h.CombinatoricsGraphNs350 Φ hM).trans (add_le_add le_rfl h_lt_hyp_194) }, fun _ => rfl,
    fun δ schemes_curves_eq_lem_248 N φ hφ n n' hn hk => ?_⟩
  exact (schemes_curves_eq_lem_248 N φ hφ n n' hn hk).trans (convex_measure_prop_lem_1208 c φ (hφ Unit) hn hk _)

end PlacedTensorLiouville.MatrixLinearNs370
