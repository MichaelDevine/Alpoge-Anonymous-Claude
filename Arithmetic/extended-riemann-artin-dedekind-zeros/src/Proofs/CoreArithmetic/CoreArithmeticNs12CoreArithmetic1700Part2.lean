module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter Topology
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem core_arithmetic_prop_lem_1700 (n : ConvexMeasureCellNs8 M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.ConvexMeasureShiftNs2 (S i)) :
    n.ConvexMeasureShiftNs2 (⨅ i, S i) := by
  obtain ⟨C, -, -, polynomial_rings_prop_lem_2038⟩ := n.convex_measure_eq_lem_7418
  refine (polynomial_rings_prop_lem_2038 _).1 (measurable_eq_lem_234 fun E _ => ?_)
  refine le_iInf fun i => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (iInf_le S i)).trans ?_
  exact convex_measure_eq_lem_5656 ((polynomial_rings_prop_lem_2038 (S i)).2 (h i)) _

private theorem core_arithmetic_eq_of_tendsto_lem_12 {L : Type} [CoreArithmeticExtendNs4 L] (z : ℕ → FilteredRingGrading L) (w : FilteredRingGrading L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (sum_ne_zero_of_abs_lem : ∀ D, MatrixLinearExpansionNs (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (sum_ne_zero_of_abs_lem D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((sum_ne_zero_of_abs_lem D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem core_arithmetic_prop_lem_3790 {p : ℕ} (hp : 1 < p) (n : ConvexMeasureCellNs8 M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.WittSubspacePointsNs4 (z D)) (lim : IsPrimeEventuallyPred8 p z w) : n.WittSubspacePointsNs4 w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, h_eq_hyp_3386⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have sum_ne_zero_of_abs_lem : ∀ D, MatrixLinearExpansionNs (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (h_eq_hyp_3386 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [core_arithmetic_eq_of_tendsto_lem_12 (fun D => z (D + D₀)) w _ he sum_ne_zero_of_abs_lem a]
  exact core_arithmetic_prop_lem_1700 n _ fun D => hz (D + D₀) _

theorem core_arithmetic_eq_lem_19052 : IsPrimeEqPred78 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact core_arithmetic_prop_lem_3790 (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (convex_measure_iff_lem_46 h).2 hD⟩

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
