module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232)

theorem WittSubspaceNs1054.mono {ω : ConvexMeasureNs10} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : towerBound → ZMod q} {x : w.A.M.F}
    {e e' τ τ' ε ε' : ℝ} (h : w.WittSubspaceNs1054 ω n a X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ) (hε : ε ≤ ε') :
    w.WittSubspaceNs1054 ω n a X x e' τ' ε' := by
  unfold WittSubspaceNs1054 ConvexMeasureNs10.ConvexMeasureNs2124 at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem WittSubspaceNs1054.convex_measure_prop_lem_1040 {ω : ConvexMeasureNs10} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ} {X : towerBound → ZMod q} {x x' : w.A.M.F}
    {e τ ε r : ℝ} (h : w.WittSubspaceNs1054 ω n a X x e τ ε) (hx : dist x x' ≤ r) : w.WittSubspaceNs1054 ω n a X x' (e + r) τ ε := by
  unfold WittSubspaceNs1054 ConvexMeasureNs10.ConvexMeasureNs2124 at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.A.primeDef_126 P x') (w.cone_2 P n a E)
        ≤ dist (w.A.primeDef_126 P x') (w.A.primeDef_126 P x) + dist (w.A.primeDef_126 P x) (w.cone_2 P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (convex_measure_le_lem_2554 P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem ArtinGaloisNs814.mono {ω : ConvexMeasureNs10} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.ArtinGaloisNs814 ω q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.ArtinGaloisNs814 ω q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix, fun X hX => ?_, fun X hX => WittSubspaceNs1054.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem ArtinGaloisNs814.coreArithmeticDef_824 {ω : ConvexMeasureNs10} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.ArtinGaloisNs814 ω q n a R B e τ ε) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs14 (ζ.Y X) := by
  exact convex_measure_eq_lem_3976 (ζ.mean X hX)

theorem ArtinGaloisNs814.convex_measure_eq_lem_1910 {ω : ConvexMeasureNs10} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.ArtinGaloisNs814 ω q n a R B e τ ε) : ConvexMeasureStruct116 ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.coreArithmeticDef_824 w hE⟩

end CombinatoricsGraphNs232

end AnalyticZeroFree
