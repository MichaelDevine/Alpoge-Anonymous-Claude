module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsZmod4Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod166Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart27
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1730
variable [IsAlgClosed K] (hM : M.mass_2 = 1) (X : ConvexMeasureNs34 a)
include hM
theorem convex_measure_eq_lem_4922 {ε : ℝ} (hε : 0 < ε) : ∃ j₀ h_step_hyp_9558, ∀ j ≥ j₀, ∀ ϱ ≥ h_step_hyp_9558, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : TensorLiouvilleUltraNs X ε, Φ.H = X.convexMeasureDef_802 j θ ϱ ∧ (∀ Z, Φ.MatrixLinearProductsNs 0 Z) ∧ (∀ Y, Φ.ConvexMeasureNs106 ε Y) ∧ Φ.CoreArithmeticNs50 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e₁ := convex_measure_eventually_of_cont_lem (E := fun η => 2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654) (by fun_prop) (by simp) hε
  have e₂ := convex_measure_eventually_of_cont_lem (E := fun η => 4 * (p + 1) * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654) (by fun_prop)
    (by simp) hε
  have e₃ := convex_measure_eventually_of_cont_lem (E := fun η => (p + 1) * (2 * η * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654) +
    p * (2 * η * norm_integral_eq_of_measurable_lem (X.f 0) + η ^ 2) + 2 * ((2 * p + 1) * η) * ((p + 1) * norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 +
      p * norm_integral_eq_of_measurable_lem (X.f 0)) + ((2 * p + 1) * η) ^ 2) (by fun_prop) (by simp) hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e₁.and (e₂.and e₃))
  obtain ⟨j₀, prop_fld_236⟩ := eventually_atTop.1 ((tendsto_order.1
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))).2
      (δ / 2) (half_pos hδ))
  obtain ⟨h_step_hyp_9558, h_step_hyp_61716⟩ := eventually_atTop.1
    ((tendsto_order.1 (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (X.f 0))).2 (δ / 2) (half_pos hδ))
  refine ⟨j₀, h_step_hyp_9558, fun j hj ϱ h_lt_hyp_82 θ hθ => ?_⟩
  have hF := convex_measure_prop_lem_1804 hM X j hθ ϱ
  obtain ⟨b₁, b₂, b₃⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg
    (div_pos two_pos (pow_pos (one_pos.trans hp) j)), by linarith [prop_fld_236 j hj, h_step_hyp_61716 ϱ h_lt_hyp_82]⟩
  refine ⟨{
    H := coreArithmeticDef_210 X j (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ)
    prop_fld_2368 g v core_arithmetic_eq_lem_15176 := hF.convex_measure_eq_lem_516 g core_arithmetic_eq_lem_15176
    convex_measure_ne_zero_lem_106 r v hr := convex_measure_eq_of_zmod_lem_520 X j _ hr v
    tail A := (convex_measure_eq_lem_5794 X j _ A).trans_le (le_add_of_nonneg_right hε.le)
    norm := by simp [convex_measure_eq_zero_lem_1024, hε.le]
    mean := by simp [convex_measure_eq_zero_lem_958, hε.le]
    abs_le_lem_984 i hi := (hF.abs_le_lem_984 i hi).trans b₁
    abs_le_fld := hF.abs_le_lem_1332.trans b₁
    CombinatoricsGraphNs350 := hF.CombinatoricsGraphNs350.trans (by linarith) }, rfl, fun Z IsConvexMeasureExistsPred82 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using hF.nat_deg_exists_lem_2 IsConvexMeasureExistsPred82
  · linarith [hF.polynomialRingsDef_42 hY, le_mul_of_one_le_right hε.le
      (one_le_pow₀ (le_add_of_nonneg_right (convex_measure_eq_zero_lem_728 _)) : 1 ≤ (1 + norm_integral_eq_of_measurable_lem (Y.f 0 ⊞₂ X.h 0)) ^ 2)]
  · simpa using convex_measure_prop_lem_1796 X j θ ϱ φ (hφ Unit) hn hk

theorem convex_measure_eq_lem_6286 (j θ ϱ) : X.convexMeasureDef_802 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (zmodDef_148 X.convex_measure_eq_lem_6218).convexMeasureDef_436 j (0 : K) (convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) := by
  have key := convex_measure_eq_lem_7134 (c := convexMeasureDef_230 p X.matrix_linear_eq_lem_3368 j θ ϱ) j (0 : K) X.matrix_linear_ne_zero_lem_712
    (fun s => (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1) (convex_measure_eq_lem_3668 X.matrix_linear_eq_lem_3368 j θ ϱ (convex_measure_eq_lem_1374 X))
    (convex_measure_eq_lem_3668 X.matrix_linear_eq_lem_3368 j θ ϱ (convex_measure_eq_lem_866 X)) (1 / 2 : ℝ≥0)
  have matrix_linear_mem_lem_2650 : (fun s => X.convex_measure_eq_lem_6218 s ⊞₂ (1 / 2 : ℝ≥0) • X.V) = fun s => X.F (absZmodDef_4 (e p 0) s) := by
    funext s; rw [zmod_eq_lem_36]; exact (X.matrix_linear_eq_lem_5148 s).1
  rwa [matrix_linear_mem_lem_2650, mul_one_div] at key

theorem convex_measure_eq_lem_2188 (h : FilteredRingGrading.ConvexMeasureShiftNs (X.h 1) (X.f 1)) (j θ ϱ) :
    a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.convexMeasureDef_802 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.det_sum_exists_lem.V') =
      (zmodDef_148 X.convex_measure_eq_lem_6218).convexMeasureDef_436 j (0 : K) (convexMeasureDef_230 p h j θ ϱ) := by
  obtain ⟨γ, hinf, hγ⟩ := zmod_eq_lem_928 (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hz : a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.f 0) = X.h 1 := by rw [convex_measure_eq_lem_1302, zmod_ne_zero_lem_76]; rfl
  have hz' : a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.h 0) = X.f 1 := by rw [convex_measure_eq_lem_6280, convex_measure_eq_lem_3572]; rfl
  have h' : FilteredRingGrading.ConvexMeasureShiftNs (a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.f 0))
      (a.convexMeasureDef_370 (primeDef_232 p 0 1) (X.det_sum_exists_lem.h 0)) := hz ▸ hz' ▸ h
  have hc := convex_measure_eq_lem_806 (p := p) X.det_sum_exists_lem.matrix_linear_eq_lem_3368 j θ ϱ (a.hom (primeDef_232 p 0 1)) (a.matrixLinearDef_900 (primeDef_232 p 0 1) Unit) h'
  rw [convex_measure_eq_lem_4978 h h' hz.symm hz'.symm, convex_measure_eq_lem_6286 hM X.det_sum_exists_lem, ConvexMeasureNs1594.convexMeasureDef_370,
    convex_measure_eq_lem_6302 (p := p) _ _ _ _ _ _ _ hc.1 hc.2]
  have matrix_linear_mem_lem_2650 : (fun s => ConvexMeasureNs826.matrix_linear_prop_lem_2170 _ _ (X.det_sum_exists_lem.convex_measure_eq_lem_6218 s)) = fun s => X.convex_measure_eq_lem_6218 (γ • s) :=
    funext (convex_measure_eq_of_zmod_lem_60 X hinf hγ)
  rw [matrix_linear_mem_lem_2650, ← zmod_eq_lem_362 (K := K) (p := p), convex_measure_eq_of_zmod_lem_82, hγ, mul_zero]
  rfl

theorem TensorLiouvilleUltraNs.deriv_exists_of_mvpoly_poly_lem_14 {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : TensorLiouvilleUltraNs X η) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M),
    (∀ g, a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) c.z = c.z ∧ a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 g) c.z' = c.z') →
    (∀ i ≤ 1, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.f i) ∧ FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (X.h i)) →
    ∃ Φ' : TensorLiouvilleUltraNs X ε, (∀ v, Φ'.H v = c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H v)) ∧ ∀ δ, Φ.CoreArithmeticNs50 δ → Φ'.CoreArithmeticNs50 δ := by
  have e₁ := convex_measure_eventually_of_cont_lem (E := fun η => 3 * η) (by fun_prop) (by simp) hε
  have e₂ := convex_measure_eventually_of_cont_lem (E := fun η => η + 2 * ((p + 1) * √(2 * η)) *
    ((p + 1) * (norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + norm_integral_eq_of_measurable_lem (X.f 0)))) (by fun_prop) (by simp) hε
  obtain ⟨η, ⟨b₁, b₂⟩, hη⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun Φ c inv polynomial_rings_prop_lem_2038 => ?_⟩
  have hc : ConvexMeasureNs28 X c := ⟨inv, polynomial_rings_prop_lem_2038⟩
  refine ⟨{
    H := fun v => c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (Φ.H v)
    prop_fld_2368 g v core_arithmetic_eq_lem_15176 := by rw [hc.convex_measure_eq_lem_1516, Φ.prop_fld_2368 g v core_arithmetic_eq_lem_15176]
    convex_measure_ne_zero_lem_106 r v hr := by rw [Φ.convex_measure_ne_zero_lem_106 r v hr]
    tail A := by
      have e := FilteredRingGrading.measurable_abs_integral_le_lem_2 A (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀)
      rw [convex_measure_le_lem_2300, ← FilteredRingGrading.measurable_abs_integral_le_lem_2, sq_eq_sq₀ dist_nonneg dist_nonneg] at e
      linarith [Φ.tail A]
    norm := by rw [convex_measure_eq_lem_2442]; linarith [Φ.norm]
    mean := by rw [convex_measure_eq_lem_2596]; linarith [Φ.mean]
    abs_le_lem_984 i hi := (hc.abs_le_lem_984 Φ i hi).trans (by linarith)
    abs_le_fld := (hc.abs_le_lem_1332 Φ).trans (by linarith)
    CombinatoricsGraphNs350 := (hc.CombinatoricsGraphNs350 Φ hM).trans (by linarith) }, fun _ => rfl,
    fun δ hs N φ hφ n n' hn hk =>
      (hs N φ hφ n n' hn hk).trans (convex_measure_prop_lem_1208 c φ (hφ Unit) hn hk _)⟩

end PlacedTensorLiouville.MatrixLinearNs370
