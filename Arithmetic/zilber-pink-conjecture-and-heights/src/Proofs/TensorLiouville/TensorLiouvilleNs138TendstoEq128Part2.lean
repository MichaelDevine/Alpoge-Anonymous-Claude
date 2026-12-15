module

public import Proofs.TensorLiouville.TensorLiouvilleNs138AbsExists42Part2
public import Proofs.CoreArithmetic.TensorLiouvilleNs138CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.TensorLiouvilleNs138
open TensorLiouvilleNs162 CoreArithmeticNs176
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
  {s : I → ℝ}
variable [∀ i, CoreArithmeticNs176 (X i)]

omit [∀ i, CoreArithmeticNs176 (X i)] in
theorem tendsto_eq_lem_128 (x y : TensorLiouvilleNs184 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰
      (𝓝 (dist (mk x) (mk y) ^ 2)) :=
  ((tendsto_eq_lem_554 x y).pow 2).congr fun i => by rw [mul_pow, sq_abs]

theorem convex_measure_le_lem_3732 (x y : TensorLiouvilleNs184 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : TensorLiouvilleNs184 𝒰 X o s, ∀ i, z.val i = polynomial_rings_eq_lem_2166 (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => polynomial_rings_eq_lem_2166 (x.val i) (y.val i) t,
    abs_eventually_lem_10 x (D := dist (mk x) (mk y) + 1) ((abs_eventually_lem_6 x y).mono fun i hi => ?_)⟩,
    fun _ => rfl⟩
  rw [dist_comm, convex_measure_mem_lem_296 _ _ ht]
  calc |s i| * (t * dist (x.val i) (y.val i)) ≤ |s i| * dist (x.val i) (y.val i) := by
        gcongr; exact mul_le_of_le_one_left dist_nonneg ht.2
    _ ≤ _ := hi

theorem tensor_liouville_le_lem_30 (x y z : TensorLiouvilleNs184 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = polynomial_rings_eq_lem_2166 (x.val i) (y.val i) t) (p : TensorLiouvilleNs162 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 -
        t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ : ∃ w : TensorLiouvilleNs184 𝒰 X o s, TensorLiouvilleNs162.mk w = p := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_eq_lem_128 w z)
    ((((tendsto_eq_lem_128 w x).const_mul (1 - t)).add ((tendsto_eq_lem_128 w y).const_mul t)).sub
      ((tendsto_eq_lem_128 x y).const_mul (t * (1 - t)))) fun i => ?_
  have core_arithmetic_mem_lem_832 := convex_measure_le_lem_3406 (x.val i) (y.val i) (w.val i) ht
  rw [← h i] at core_arithmetic_mem_lem_832
  have := mul_le_mul_of_nonneg_left core_arithmetic_mem_lem_832 (sq_nonneg (s i))
  linarith

theorem tensor_liouville_prop_lem_148 : CoreArithmeticNs176 (TensorLiouvilleNs162 𝒰 X o s) := by
  refine { toCompleteSpace := tensor_liouville_eq_lem_394, prop_fld_756 := fun x y => ?_ }
  obtain ⟨x, rfl⟩ : ∃ x' : TensorLiouvilleNs184 𝒰 X o s, TensorLiouvilleNs162.mk x' = x := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ : ∃ y' : TensorLiouvilleNs184 𝒰 X o s, TensorLiouvilleNs162.mk y' = y := SeparationQuotient.surjective_mk y
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  obtain ⟨z, hz⟩ := convex_measure_le_lem_3732 x y ht
  refine ⟨mk z, fun p => ?_⟩
  have := tensor_liouville_le_lem_30 x y z ht hz p
  linarith

end PlacedTensorLiouville.TensorLiouvilleNs138
