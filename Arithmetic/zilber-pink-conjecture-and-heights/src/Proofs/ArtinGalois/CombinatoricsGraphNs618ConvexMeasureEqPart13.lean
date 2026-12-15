module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Defect
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L}

theorem CoreArithmeticNs3832.convex_measure_eq_zero_lem_854 {u : h.W.M.F} (hu : CoreArithmeticNs3832 h u) : u.integrable_integral_eq_of_tendsto_lem = 0 := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact (h.W.convex_measure_eq_zero_lem_364 hx).1

theorem CoreArithmeticNs3832.coreArithmeticDef_824 {u : h.W.M.F} (hu : CoreArithmeticNs3832 h u) : ConvexMeasureConeNs14 u := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact convex_measure_eq_lem_858 hx

theorem CoreArithmeticNs3832.smul {u : h.W.M.F} (hu : CoreArithmeticNs3832 h u) (t : ℝ≥0) : CoreArithmeticNs3832 h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · subst ht
    refine ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩, ?_⟩
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    exact h.W.integral_ne_zero_lem_4
  · refine ⟨x.tensorLiouvilleDef_6 t, ?_, h.W.scale t x ht hx⟩
    obtain ⟨I, h_eq_hyp_9140⟩ := hx
    exact ⟨I, h_eq_hyp_9140.tensorLiouvilleDef_6 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem core_arithmetic_eq_lem_18084 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) : CoreArithmeticNs3832 h (IsMvpolyPolyIdealEqZeroPred12 h.W Z) := by
  exact ⟨_, convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82, rfl⟩

theorem core_arithmetic_eq_lem_6630 (B : WittSubspaceNs122) : CoreArithmeticNs3832 h (B.mvpoly_poly_eq_lem_14 h.W) := by
  have hg : ConvexMeasureNs1526 B.g.1 := B.g.2
  exact ⟨(ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1, (convex_measure_eq_lem_3806 B.I).move hg, (h.W.convex_measure_eq_zero_lem_816 B.g (convex_measure_eq_lem_3806 B.I)).symm⟩

theorem CoreArithmeticNs3832.prime_spectrum_ideal_norm_ideal_le_lem_2 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {u u' : h.W.M.F} (hu : CoreArithmeticNs3832 h u) (hu' : CoreArithmeticNs3832 h u') :
    dist ((h.norm_iff_lem p).nu_2 u) ((h.norm_iff_lem p).nu_2 u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  rw [hI p x x' hx hx', core_arithmetic_eq_zero_lem_808 (h.W.convex_measure_eq_zero_lem_364 hx).1, core_arithmetic_eq_zero_lem_808 (h.W.convex_measure_eq_zero_lem_364 hx').1]

theorem CoreArithmeticNs3832.core_arithmetic_eq_of_prime_lem_50 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {u u' : h.W.M.F} (hu : CoreArithmeticNs3832 h u)
    (hu' : CoreArithmeticNs3832 h u') (t : ℝ≥0) :
    dist ((h.norm_iff_lem p).nu_2 (t • u)) ((h.norm_iff_lem p).nu_2 (t • u')) = t * dist u u' := by
  rw [(hu.smul t).prime_spectrum_ideal_norm_ideal_le_lem_2 hI p (hu'.smul t), CoreArithmeticNs3666.convex_measure_eq_zero_lem]

end AnalyticZeroFree.Field.Quantitative
