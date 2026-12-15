module

public import Proofs.TensorLiouville.TensorLiouvilleNs138AbsExists42
public import Proofs.CoreArithmetic.TensorLiouvilleNs138CoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMem

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs138
open TensorLiouvilleNs162 CoreArithmeticNs176
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, CoreArithmeticNs176 (X i)]

omit [∀ i, CoreArithmeticNs176 (X i)] in
theorem tendsto_eq_lem_128 (x y : TensorLiouvilleNs184 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendsto_eq_lem_554 x y).pow 2

theorem convex_measure_le_lem_3732 (x y : TensorLiouvilleNs184 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : TensorLiouvilleNs184 𝒰 X o s, ∀ i, z.val i = polynomial_rings_eq_lem_2166 (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => polynomial_rings_eq_lem_2166 (x.val i) (y.val i) t,
    abs_eventually_lem_10 x ((abs_eventually_lem_6 x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, convex_measure_mem_lem_296 _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem tensor_liouville_le_lem_30 (x y z : TensorLiouvilleNs184 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = polynomial_rings_eq_lem_2166 (x.val i) (y.val i) t) (p : TensorLiouvilleNs162 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_eq_lem_128 w z) ((((tendsto_eq_lem_128 w x).const_mul (1 - t)).add
    ((tendsto_eq_lem_128 w y).const_mul t)).sub ((tendsto_eq_lem_128 x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (convex_measure_le_lem_3406 (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem tensor_liouville_prop_lem_148 : CoreArithmeticNs176 (TensorLiouvilleNs162 𝒰 X o s) where
  toCompleteSpace := tensor_liouville_eq_lem_394
  prop_fld_756 p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := convex_measure_le_lem_3732 x y ht
    exact ⟨mk z, fun w => (tensor_liouville_le_lem_30 x y z ht hz w).trans_eq (by ring)⟩

end PlacedTensorLiouville.TensorLiouvilleNs138
