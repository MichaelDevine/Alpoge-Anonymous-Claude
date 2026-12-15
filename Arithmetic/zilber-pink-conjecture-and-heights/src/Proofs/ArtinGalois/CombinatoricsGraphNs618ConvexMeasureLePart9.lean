module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart8
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem WittSubspaceNs1054.convex_measure_le_lem_586 {ω : ConvexMeasureNs10} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : towerBound → convexMeasureDef_696 w.D q} {x : w.W.M.F} {e τ τ' ε T : ℝ}
    (h : w.WittSubspaceNs1054 ω n a β X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : towerBound → ZMod ((P : ℕ) ^ n), w.ConvexMeasureNs1418 P n τ E (w.artinGaloisDef_1058 β X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.WittSubspaceNs1054 ω n a β X x (e + 4 * coreArithmeticDef_620 (τ + τ') T) τ' ε := by
  unfold CombinatoricsGraphNs232.WittSubspaceNs1054 at h ⊢
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h le_rfl fun P hP hQ E' h_exp_le_hyp_114 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.combinatoricsGraphDef_32.convex_measure_le_of_log_prime_lem P ha polynomial_rings_lt_lem_106 hE.deriv_norm_eventually_lem h_exp_le_hyp_114.deriv_norm_eventually_lem (hE.convex_measure_eq_zero_lem_774 h_exp_le_hyp_114) hτ (hT P hP)
  calc dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.cone_2 P n a E')
      ≤ dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.cone_2 P n a E) + dist (w.combinatoricsGraphDef_32.cone_2 P n a E) (w.combinatoricsGraphDef_32.cone_2 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * coreArithmeticDef_620 (τ + τ') T := add_le_add (hQ E hE) hd

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
