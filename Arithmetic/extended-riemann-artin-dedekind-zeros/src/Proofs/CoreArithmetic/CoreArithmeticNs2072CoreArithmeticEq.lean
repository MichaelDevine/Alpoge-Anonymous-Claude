module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2072

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem core_arithmetic_eq_lem_12242 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ φ, w.ConvexMeasureNs1206 sc q (a φ)) :
    MatrixLinearExpansionNs (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => (J φ).toArtinGaloisNs814.toConvexMeasureNs1988))
      (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1) 0 := by
  classical
  intro X hX
  set V : σ × Fin (r + 1) → towerBound → ZMod q := fun α o => X o α
  obtain ⟨hV, h_step_hyp_26658⟩ := convex_measure_iff_lem_316.1 (show MatrixLinearNs1134 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := convex_measure_mem_lem_294 h_step_hyp_26658 (x := fun α => (J α.1).toArtinGaloisNs814.toConvexMeasureNs1988.Y (V α))
    (fun α => ⟨convex_measure_mem_lem_406 w.A.prod ((J α.1).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ (hV α)), (J α.1).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ (hV α)⟩)
  have e : (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => (J φ).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
      (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1).Y X := by
    show (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin (r + 1) => ((r - (l : ℕ) : ℕ) : ℝ≥0) •
        core_arithmetic_prop_lem_1546 Finset.univ fun φ : σ => (J φ).toArtinGaloisNs814.toConvexMeasureNs1988.Y (V (φ, l))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α : σ × Fin (r + 1) =>
        (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0) • (J α.1).toArtinGaloisNs814.toConvexMeasureNs1988.Y (V α)
    simp only [add_zero]
    have hu : ∀ α : σ × Fin (r + 1), ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) • (J α.1).toArtinGaloisNs814.toConvexMeasureNs1988.Y (V α) ∈ 𝒦 :=
      fun α => hK.smul _ _ (hmem α)
    rw [hK.core_arithmetic_eq_lem_23568 (Equiv.prodComm (Fin (r + 1)) σ).toEmbedding hu
      (fun α hα => absurd ⟨(Equiv.prodComm (Fin (r + 1)) σ).symm α,
        (Equiv.prodComm (Fin (r + 1)) σ).apply_symm_apply α⟩ hα),
]
    refine Eq.symm ((hK.core_arithmetic_eq_lem_576 (τ := σ)
      (w := fun p : Fin (r + 1) × σ => ((r - (p.1 : ℕ) : ℕ) : ℝ≥0) • (J p.2).toArtinGaloisNs814.toConvexMeasureNs1988.Y (V (p.2, p.1)))
      (fun p => hu (p.2, p.1))).trans ?_)
    congr 1
    funext l
    exact (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336 ((r - (l : ℕ) : ℕ) : ℝ≥0) Finset.univ
      fun φ : σ => (J φ).toArtinGaloisNs814.toConvexMeasureNs1988.Y (V (φ, l))).symm
  rw [e, dist_self]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2072
