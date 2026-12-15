module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.ConvexMeasure.ConvexMeasureNs218Zmod182
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs1432.ArtinGaloisNs1882
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_of_prime_zmod_lem_2 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (P : Nat.Primes) {ν ν' : Type} [Fintype ν] [Fintype ν']
    {n n' : ℕ} {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {A' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, ConvexMeasureNs1910 n (A i)) (hA' : ∀ i, ConvexMeasureNs1910 n' (A' i))
    {E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} {E' : ν' × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n')}
    {V : ν → towerBound → 𝓞 L} {V' : ν' → towerBound → 𝓞 L} {ε ε' : ℝ} (hE : w.IsPrimeZmodPropPred2 P n ε E V) (h_exp_le_hyp_114 : w.IsPrimeZmodPropPred2 P n' ε' E' V') :
    0 ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (A i) (E i))
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n' (A' i) (E' i)) := by
  classical
  have h_step_hyp_4904 : MatrixLinearNs1134 fun o i => E i o := hE.1
  have h_ne_zero_hyp_1642 : MatrixLinearNs1134 fun o i => E' i o := h_exp_le_hyp_114.1
  have h_lt_hyp_2190 : ∀ i, MatrixLinearNs1134 (E i) := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316.mp h_step_hyp_4904).1
  have h_step_hyp_32990 : ∀ j, MatrixLinearNs1134 (E' j) := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316.mp h_ne_zero_hyp_1642).1
  have single : ∀ i j, 0 ≤ tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.cone_2 P n (A i) (E i)) (w.combinatoricsGraphDef_32.cone_2 P n' (A' j) (E' j)) := by
    intro i j
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2]
    split_ifs with h
    · rw [((w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_6734 _ _).1]
      exact AnalyticZeroFree.Cone.core_arithmetic_lt_lem_72 _ (hA i) (h_lt_hyp_2190 i)
        ((AnalyticZeroFree.Cone.ConvexMeasureNs218.convex_measure_prop_of_zmod_lem_258 _ (hA' j) (h_step_hyp_32990 j)).convex_measure_eq_lem_7594 (h_step_hyp_32990 j).1)
    · simp
  set u := fun i => w.combinatoricsGraphDef_32.cone_2 P n (A i) (E i)
  set v := fun j => w.combinatoricsGraphDef_32.cone_2 P n' (A' j) (E' j)
  calc (0 : ℝ) ≤ ∑ i, ∑ j, tensorLiouvilleDef_126 (u i) (v j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => single i j
    _ ≤ ∑ i, tensorLiouvilleDef_126 (u i) (core_arithmetic_prop_lem_1546 Finset.univ v) := Finset.sum_le_sum fun i _ => abs_sum_le_lem_160 _ _ _
    _ = ∑ i, tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ v) (u i) := Finset.sum_congr rfl fun i _ => convex_measure_eq_lem_500 _ _
    _ ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ v) (core_arithmetic_prop_lem_1546 Finset.univ u) := abs_sum_le_lem_160 _ _ _
    _ = tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ v) := convex_measure_eq_lem_500 _ _

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs1432.ArtinGaloisNs1882
