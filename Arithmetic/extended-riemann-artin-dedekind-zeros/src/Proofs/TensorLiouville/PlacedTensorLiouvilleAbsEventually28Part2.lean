module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace TensorLiouvilleNs162
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, CoreArithmeticNs3666 (X i)] {s : I → ℝ}
theorem abs_eventually_lem_28 (a : ℝ≥0) (x : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h := CoreArithmeticNs3666.convex_measure_eq_lem_6884 a (x.val i)
  simp only [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem] at h
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def tensorLiouvilleDef_44 (a : ℝ≥0) (x : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s) : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, abs_eventually_lem_28 a x⟩
private theorem tensor_liouville_eq_lem_800 (a : ℝ≥0) (x y : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s) :
    dist (mk (tensorLiouvilleDef_44 a x)) (mk (tensorLiouvilleDef_44 a y)) = a * dist (mk x) (mk y) := by
  refine tendsto_nhds_unique (tendsto_eq_lem_554 _ _) (((tendsto_eq_lem_554 x y).const_mul (a : ℝ)).congr
    fun i => ?_)
  show _ = |s i| * dist (a • x.val i) (a • y.val i)
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  ring
theorem tensor_liouville_eq_lem_274 (a : ℝ≥0) (x y : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (tensorLiouvilleDef_44 a x) = mk (tensorLiouvilleDef_44 a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  rw [← dist_eq_zero, tensor_liouville_eq_lem_800, hxy, dist_self, mul_zero]
def smul (a : ℝ≥0) : TensorLiouvilleNs162 𝒰 X (fun _ => 0) s → TensorLiouvilleNs162 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (tensorLiouvilleDef_44 a x)) (tensor_liouville_eq_lem_274 a)
def mvpoly_poly_eq_lem_20 : TensorLiouvilleNs162 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem tensor_liouville_eq_lem_470 (x : TensorLiouvilleNs162 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := tendsto_surj_abs_eq_lem x
  show mk (tensorLiouvilleDef_44 1 x) = mk x
  exact abs_eventually_lem (Eventually.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem tensor_liouville_eq_lem_30 (a b : ℝ≥0) (x : TensorLiouvilleNs162 𝒰 X (fun _ => 0) s) :
    smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := tendsto_surj_abs_eq_lem x
  show mk (tensorLiouvilleDef_44 (a * b) x) = mk (tensorLiouvilleDef_44 a (tensorLiouvilleDef_44 b x))
  exact abs_eventually_lem (Eventually.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : TensorLiouvilleNs162 𝒰 X (fun _ => 0) s) : smul 0 x = mvpoly_poly_eq_lem_20 := by
  obtain ⟨x, rfl⟩ := tendsto_surj_abs_eq_lem x
  show mk (tensorLiouvilleDef_44 0 x) = mk ⟨fun _ => 0, 0, by simp⟩
  exact abs_eventually_lem (Eventually.of_forall fun i => CoreArithmeticNs3666.zero_smul' (x.val i))
theorem tensor_liouville_eq_lem_858 (a : ℝ≥0) (x y : TensorLiouvilleNs162 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := tendsto_surj_abs_eq_lem x
  obtain ⟨y, rfl⟩ := tendsto_surj_abs_eq_lem y
  exact tensor_liouville_eq_lem_800 a x y
theorem abs_eq_lem_1472 (a b : ℝ≥0) (x : TensorLiouvilleNs162 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x mvpoly_poly_eq_lem_20 := by
  obtain ⟨x, rfl⟩ := tendsto_surj_abs_eq_lem x
  refine tendsto_nhds_unique (tendsto_eq_lem_554 (tensorLiouvilleDef_44 a x) (tensorLiouvilleDef_44 b x))
    (((tendsto_eq_lem_554 x ⟨fun _ => 0, 0, by simp⟩).const_mul _).congr fun i => ?_)
  show |(a:ℝ) - b| * (|s i| * dist (x.val i) 0) = |s i| * dist (a • x.val i) (b • x.val i)
  rw [CoreArithmeticNs3666.abs_eq_fld]
  ring
end TensorLiouvilleNs162
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, CoreArithmeticNs3666 (X i)]
    (s : I → ℝ) : CoreArithmeticNs3666 (TensorLiouvilleNs162 𝒰 X (fun _ => 0) s) where
  zero := TensorLiouvilleNs162.mvpoly_poly_eq_lem_20
  smul := TensorLiouvilleNs162.smul
  one_smul := TensorLiouvilleNs162.tensor_liouville_eq_lem_470
  mul_smul := TensorLiouvilleNs162.tensor_liouville_eq_lem_30
  zero_smul' := TensorLiouvilleNs162.zero_smul'
  tensor_liouville_eq_lem_858 := TensorLiouvilleNs162.tensor_liouville_eq_lem_858
  abs_eq_fld := TensorLiouvilleNs162.abs_eq_lem_1472
namespace TensorLiouvilleNs162
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, CoreArithmeticNs3666 (X i)] {s : I → ℝ}
open CoreArithmeticNs3666
theorem core_arithmetic_eq_lem_208 (a : ℝ≥0) (x : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s) : a • mk x = mk (tensorLiouvilleDef_44 a x) := rfl
theorem convex_measure_eq_lem_136 : (0 : TensorLiouvilleNs162 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_eq_lem_524 (x : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * norm_integral_eq_of_measurable_lem (x.val i)) 𝒰 (𝓝 (norm_integral_eq_of_measurable_lem (mk x))) := by
  simp only [norm_integral_eq_of_measurable_lem]
  rw [convex_measure_eq_lem_136]
  exact tendsto_eq_lem_554 x _
theorem tendsto_eq_lem_540 (x y : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * tensorLiouvilleDef_126 (x.val i) (y.val i)) 𝒰 (𝓝 (tensorLiouvilleDef_126 (mk x) (mk y))) := by
  have h := ((((tendsto_eq_lem_524 x).pow 2).add ((tendsto_eq_lem_524 y).pow 2)).sub
    ((tendsto_eq_lem_554 x y).pow 2)).div_const 2
  refine h.congr fun i => ?_
  simp only [tensorLiouvilleDef_126, mul_pow, sq_abs]
  ring
theorem tensor_liouville_eq_lem_900 [∀ i, CoreArithmeticNs176 (X i)] (x y : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s) :
    ∃ z : TensorLiouvilleNs184 𝒰 X (fun _ => 0) s,
      (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨m, hm⟩ := convex_measure_le_lem_3732 x y ht
  refine ⟨tensorLiouvilleDef_44 2 m, fun i => ?_, ?_⟩
  · show (2 : ℝ≥0) • m.val i = (2 : ℝ≥0) • CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (x.val i) (y.val i) (1 / 2)
    rw [hm]
  · show (2 : ℝ≥0) • CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (mk x) (mk y) (1 / 2) = mk (tensorLiouvilleDef_44 2 m)
    rw [tensor_liouville_eq_lem_432 x y m ht hm]
    rfl
end TensorLiouvilleNs162

end PlacedTensorLiouville
