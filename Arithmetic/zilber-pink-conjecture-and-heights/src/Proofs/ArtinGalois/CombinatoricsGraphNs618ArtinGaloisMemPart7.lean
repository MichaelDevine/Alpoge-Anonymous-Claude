module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure402

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2830
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

open Classical in
theorem artin_galois_mem_of_prime_zmod_lem {ν : Type} [Fintype ν] [DecidableEq ν] (P : Nat.Primes) (n : ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i))
    (E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun o i => E i o)
    (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun γ => core_arithmetic_prop_lem_1546 Finset.univ fun τ' =>
        if (γ, τ') ∈ injSumDef_2 then w.combinatoricsGraphDef_32.cone_2 P n (a (γ, τ')) (E (γ, τ')) else 0) =
      core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have h_eq_hyp_4118 := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 hE
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (AnalyticZeroFree.convex_measure_eq_of_zmod_lem_4 hE)
      (x := fun i => primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a i) (E i))
      fun i => ⟨(AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.combinatoricsGraphDef_32.sys P h7) (ha i)).coreArithmeticDef_824 _ (h_eq_hyp_4118 i),
        (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.combinatoricsGraphDef_32.sys P h7) (ha i)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 i)⟩
    have h_eq_zero_hyp_58 : (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 0 = 0 := by
      have h := AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (w.combinatoricsGraphDef_32.core P) (∅ : Finset Unit) (fun _ => 0)
      simpa [core_arithmetic_prop_lem_1546] using h
    have hif : ∀ i, (if i ∈ injSumDef_2 then w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i) else 0) =
        (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a i) (E i)) := by
      intro i
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
      split_ifs with hi
      · rfl
      · rw [ha0 i hi, AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 (w.combinatoricsGraphDef_32.sys P h7) (h_eq_hyp_4118 i), h_eq_zero_hyp_58]
    have core_arithmetic_prop_lem_2620 : (fun γ => core_arithmetic_prop_lem_1546 Finset.univ fun τ' =>
        if (γ, τ') ∈ injSumDef_2 then w.combinatoricsGraphDef_32.cone_2 P n (a (γ, τ')) (E (γ, τ')) else 0) =
        fun γ => (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a (γ, τ')) (E (γ, τ'))) := by
      funext γ
      rw [AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (w.combinatoricsGraphDef_32.core P)]
      exact convex_measure_eq_lem_5068 fun τ' _ => hif (γ, τ')
    rw [core_arithmetic_prop_lem_2620, ← AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (w.combinatoricsGraphDef_32.core P)]
    have hr : (fun i => w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i)) =
        fun i => (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a i) (E i)) := by
      funext i
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
    rw [hr, ← AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (w.combinatoricsGraphDef_32.core P)]
    congr 1
    rw [← AnalyticZeroFree.Cone.ConvexMeasureNs620.convex_measure_eq_lem_6858 hK Finset.univ Finset.univ (fun q => hmem q),
      Finset.univ_product_univ]
  · have hz : ∀ i, w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i) = 0 := fun i => by
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_neg h7]
    simp only [hz, ite_self, AnalyticZeroFree.convex_measure_eq_zero_lem_460]

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs2830
