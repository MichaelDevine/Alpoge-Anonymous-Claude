module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

private theorem artin_galois_le_of_prime_lem_28 (P : Nat.Primes) (x y : w.W.M.F) : dist (w.zmodZmodDef P x) (w.zmodZmodDef P y) ≤ dist x y := by
  unfold zmodZmodDef
  split_ifs with hP
  · exact w.convex_measure_le_lem_2554 _ x y
  · simp only [dist_self]
    exact dist_nonneg

theorem WittSubspaceNs1054.mono {ω : ConvexMeasureNs10} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : towerBound → convexMeasureDef_696 w.D q}
    {x : w.W.M.F} {e e' τ τ' ε ε' : ℝ} (h : w.WittSubspaceNs1054 ω n a β X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ)
    (hε : ε ≤ ε') : w.WittSubspaceNs1054 ω n a β X x e' τ' ε' := by
  unfold WittSubspaceNs1054 ConvexMeasureNs10.ConvexMeasureNs2124 at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem WittSubspaceNs1054.convex_measure_prop_lem_1040 {ω : ConvexMeasureNs10} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : towerBound → convexMeasureDef_696 w.D q}
    {x x' : w.W.M.F} {e τ ε r : ℝ} (h : w.WittSubspaceNs1054 ω n a β X x e τ ε) (hx : dist x x' ≤ r) :
    w.WittSubspaceNs1054 ω n a β X x' (e + r) τ ε := by
  unfold WittSubspaceNs1054 ConvexMeasureNs10.ConvexMeasureNs2124 at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.zmodZmodDef P x') (w.combinatoricsGraphDef_32.cone_2 P n a E)
        ≤ dist (w.zmodZmodDef P x') (w.zmodZmodDef P x) + dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.cone_2 P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (artin_galois_le_of_prime_lem_28 w P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem ArtinGaloisNs814.mono {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.ArtinGaloisNs814 ω β q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.ArtinGaloisNs814 ω β q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.coreArithmeticDef_824, ζ.fix, fun X hX => ?_, fun X hX => WittSubspaceNs1054.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.ArtinGaloisNs814 ω β q n a R B e τ ε) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) : (ζ.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by
  exact (ζ.coreArithmeticDef_824 X hX).integrable_integral_eq_of_tendsto_lem

theorem ArtinGaloisNs814.convex_measure_eq_lem_1910 {ω : ConvexMeasureNs10} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.ArtinGaloisNs814 ω β q n a R B e τ ε) : ConvexMeasureStruct116 ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.coreArithmeticDef_824 E hE⟩

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
