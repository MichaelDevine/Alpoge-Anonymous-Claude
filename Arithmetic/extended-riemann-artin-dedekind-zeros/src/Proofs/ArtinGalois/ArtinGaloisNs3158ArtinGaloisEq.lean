module
public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs3158
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

open Classical in
theorem artin_galois_eq_of_prime_zmod_lem_24 (P : Nat.Primes) {n : ℕ} {a a' : ConvexMeasureNs884 L} (ha : ∀ τ, ConvexMeasureNs1910 n (a τ))
    (ha' : ∀ τ, ConvexMeasureNs1910 n (a' τ)) (E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 fun o i => E i o) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P n ((a + a') p.2) (E p)) =
      (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P n (a p.2) (E p)) ⊞₂
        (core_arithmetic_prop_lem_1546 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P n (a' p.2) (E p)) := by
  have hu : ∀ p, MatrixLinearNs1134 (E p) := ((convex_measure_iff_lem_316 (E := E)).1 hE).1
  simp only [Pi.add_apply]
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.combinatoricsGraphDef_32.sys P h7).convex_measure_eq_zero_of_zmod_lem_32 (n := n) (E := E) hE
    have hx : ∀ p : Unit × (L ≃ₐ[ℚ] L), primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (AnalyticZeroFree.Cone.abs_mem_lem_258 _ (ha p.2))
    have hx' : ∀ p : Unit × (L ≃ₐ[ℚ] L), primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a' p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (AnalyticZeroFree.Cone.abs_mem_lem_258 _ (ha' p.2))
    have matrix_linear_le_lem_250 : ∀ p : Unit × (L ≃ₐ[ℚ] L), primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a p.2 + a' p.2) (E p) =
        primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a p.2) (E p) ⊞₂ primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a' p.2) (E p) :=
      fun p => AnalyticZeroFree.Cone.convex_measure_eq_lem_6886 _ (ha p.2) (ha' p.2) (hu p)
    have e1 := AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (w.combinatoricsGraphDef_32.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a p.2 + a' p.2) (E p)
    have e2 := AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (w.combinatoricsGraphDef_32.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a p.2) (E p)
    have matrix_linear_eq_lem_9940 := AnalyticZeroFree.Core.convex_measure_eq_lem_4208 (w.combinatoricsGraphDef_32.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a' p.2) (E p)
    rw [← e1, ← e2, ← matrix_linear_eq_lem_9940, ← (w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_510, AnalyticZeroFree.matrix_linear_eq_of_zmod_lem_40 hfl _ hx hx']
    simp only [matrix_linear_le_lem_250]
  · simp only [dif_neg h7, AnalyticZeroFree.convex_measure_eq_zero_lem_460, CoreArithmeticNs3666.convex_measure_eq_lem_2852]

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs3158
