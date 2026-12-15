module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.QuantitativeAbsLeZmodPart2
public import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1480
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_eq_of_prime_zmod_lem_6 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, ConvexMeasureNs1910 n (A i)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    {Q : towerBound → Θ} (h_le_hyp_1350 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => E i o) Q)) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (mvpoly_poly_eq_lem_28 (fun o i => E i o) Q)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A E) = ∑ i, AnalyticZeroFree.Cone.mass_2 P n (A i) := by
  classical
  have h_ncard_lt_hyp : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n A E =
      (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.combinatoricsGraphDef_32.sys P hP) n A fun o α => E α o) := by
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos hP]
    exact (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.convex_measure_eq_lem_2378 _ _ _ _).symm
  have hF : (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (IsMvpolyPolyIdealEqZeroPred12 (w.combinatoricsGraphDef_32.core P).W' (mvpoly_poly_eq_lem_28 (fun o i => E i o) Q)) =
      IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (mvpoly_poly_eq_lem_28 (fun o i => E i o) Q) := (w.combinatoricsGraphDef_32.core P).convex_measure_iff_lem_276 h_le_hyp_1350.1
  rw [h_ncard_lt_hyp, ← hF]
  refine (((w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_6734 _ _).1).trans ?_
  have h_step_hyp_57612 : MatrixLinearNs1134 fun o i => E i o := convex_measure_eq_lem_6298 h_le_hyp_1350
  have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 fun ω => E α ω := fun α => ((convex_measure_iff_lem_316 (E := E)).1 h_step_hyp_57612).1 α
  have h_step_hyp_46074 : ∀ α, IsConvexMeasureEqPred184 (fun ω => E α ω) (mvpoly_poly_eq_lem_28 (fun o i => E i o) Q) :=
    fun α ω ω' h => congrFun (convex_measure_eq_lem_7102 _ _ ω ω' h) α
  have h_sum_hyp_258 : ∀ α, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 (w.combinatoricsGraphDef_32.core P).W' (mvpoly_poly_eq_lem_28 (fun o i => E i o) Q))
      (AnalyticZeroFree.primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P hP) n (A α) fun ω => E α ω) = AnalyticZeroFree.Cone.mass_2 P n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := AnalyticZeroFree.Cone.core_arithmetic_exists_lem_244 h_le_hyp_1350 (h_eq_hyp_4118 α) (h_step_hyp_46074 α)
    rw [convex_measure_eq_lem_5488 h₂ h₁]
    exact AnalyticZeroFree.Cone.convex_measure_eq_lem_1614 (w.combinatoricsGraphDef_32.sys P hP) (hA α) (h_eq_hyp_4118 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (fun o i => E i o) Q)
      (AnalyticZeroFree.primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P hP) n (A α) fun ω => E α ω) :=
    fun α _ => ((AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.combinatoricsGraphDef_32.sys P hP) (hA α)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 α)).mono (h_step_hyp_46074 α)
  have h := (AnalyticZeroFree.Cone.convex_measure_eq_lem_894 h_le_hyp_1350 (fun α => AnalyticZeroFree.primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P hP) n (A α) fun ω => E α ω) _
    hfix).2
  show tensorLiouvilleDef_126 _ (core_arithmetic_prop_lem_1546 Finset.univ fun α => AnalyticZeroFree.primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P hP) n (A α) fun ω => E α ω) = _
  rw [core_arithmetic_prop_lem_1546, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_sum_hyp_258 α

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1480
