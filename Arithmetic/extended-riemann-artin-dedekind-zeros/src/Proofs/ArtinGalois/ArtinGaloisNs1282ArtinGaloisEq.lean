module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.QuantitativeAbsLeZmodPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1282
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_of_prime_zmod_lem (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, ConvexMeasureNs1910 n (A i)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o i => E i o) {Γ : Type}
    {Z : towerBound → Γ} (h_step_hyp_30520 : Indep (fun o i => E i o) Z) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A E) = 0 := by
  have h_ncard_lt_hyp : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A E =
      (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P hP) n A fun o i => E i o) := by
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos hP]
    exact (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.convex_measure_eq_lem_2378 _ _ _ _).symm
  rw [h_ncard_lt_hyp]
  show tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.combinatoricsGraphDef_32.A.res P) Z) _ = 0
  rw [← (w.combinatoricsGraphDef_32.core P).convex_measure_iff_lem_276 h_step_hyp_30520.2.1, ((w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_6734 _ _).1, convex_measure_eq_lem_500]
  have h_eq_hyp_8818 := AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 (w.combinatoricsGraphDef_32.sys P hP) hA
  exact convex_measure_eq_zero_lem_192 h_step_hyp_30520 (h_eq_hyp_8818.coreArithmeticDef_824 _ hE) (AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 (w.combinatoricsGraphDef_32.sys P hP) hA hE) (convex_measure_eq_lem_6708 h_step_hyp_30520.2.1)

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1282
