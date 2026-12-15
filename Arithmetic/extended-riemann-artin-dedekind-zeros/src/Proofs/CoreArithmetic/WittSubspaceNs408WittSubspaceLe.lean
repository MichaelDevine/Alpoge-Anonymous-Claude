module

public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart70

@[expose] public section

open Filter Topology
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650

namespace CoreArithmeticNs2248
variable {L : Type} [CoreArithmeticExtendNs4 L]

theorem witt_subspace_le_lem_242 {x y : FilteredRingGrading L} {δ : ℝ} (hδ : 0 ≤ δ) (h : MatrixLinearExpansionNs x y δ) : dist x y ≤ δ * √(mass_2 L) :=
  FilteredRingGrading.convex_measure_le_lem_1622 hδ (fun a => h.1 a) fun a => h.2 a

theorem closed_abs_le_lem_4 (x : FilteredRingGrading L) (δ : ℝ) : IsClosed {z : FilteredRingGrading L | MatrixLinearExpansionNs x z δ} := by
  have eq : {z : FilteredRingGrading L | MatrixLinearExpansionNs x z δ} = {z | x.convex_measure_eq_lem_126 (-δ) ≤ z} ∩ {z | z ≤ x.convex_measure_eq_lem_126 δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (FilteredRingGrading.closed_abs_eq_zero_lem.preimage (continuous_const.prodMk continuous_id)).inter
    (FilteredRingGrading.closed_abs_eq_zero_lem.preimage (continuous_id.prodMk continuous_const))

theorem tendsto_prime_eq_lem_8 (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem core_arithmetic_le_lem_3692 (p : ℕ) [Fact p.Prime] {y y' : FilteredRingGrading L} {c : ℝ}
    (h : ∀ᶠ D in atTop, MatrixLinearExpansionNs y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendsto_prime_eq_lem_8 p |c|).mul_const √(mass_2 L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact witt_subspace_le_lem_242 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end CoreArithmeticNs2248

open CoreArithmeticNs2248 in
theorem core_arithmetic_lt_lem_322 : CoreArithmeticNs2248 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have matrix_linear_le_lem_666 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendsto_prime_eq_lem_8 p |c|).mul_const √(mass_2 (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (witt_subspace_le_lem_242 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := FilteredRingGrading.matrix_exists_of_lin_indep_lem (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete matrix_linear_le_lem_666
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (closed_abs_le_lem_4 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine core_arithmetic_le_lem_3692 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := witt_subspace_le_lem_242 hc h
    rwa [show mass_2 (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end ArtinDedekindLSeries.WittSubspaceNs408
