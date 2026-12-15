module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart7
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_3512 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    ConvexMeasureNs188.sumDef_528 (-a) (ConvexMeasureNs188.sumDef_528 a v) = v := by
  simp only [ConvexMeasureNs188.sumDef_528, Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174, neg_add_cancel, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

theorem artin_galois_eq_lem_3550 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    ConvexMeasureNs188.sumDef_528 a (ConvexMeasureNs188.sumDef_528 (-a) v) = v := by
  simp only [ConvexMeasureNs188.sumDef_528, Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174, add_neg_cancel, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

def artinGaloisDef_1406 {R : Type} [CommRing R] {ι G : Type} {r : ℕ} (s : G → R) :
    ((ι × Fin (r + 1)) × G → R) ≃ ((ι × Fin (r + 1)) × G → R) where
  toFun V ν := ConvexMeasureNs188.sumDef_528 (s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  invFun V ν := ConvexMeasureNs188.sumDef_528 (-s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  left_inv V := by
    funext ν
    exact congrFun (artin_galois_eq_lem_3512 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  right_inv V := by
    funext ν
    exact congrFun (artin_galois_eq_lem_3550 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2

open Classical in
theorem artin_galois_eq_of_prime_zmod_lem_48 {P : Nat.Primes} {n : ℕ} {κ : Type} [Fintype κ] {r : ℕ}
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 (fun o i => E i o)) :
    MatrixLinearNs1134 (fun o (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      ConvexMeasureNs188.sumDef_528 (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (artinGaloisDef_1406 s)

set_option maxHeartbeats 800000 in
open Classical in
theorem artin_galois_eq_of_prime_zmod_lem_30 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, ConvexMeasureNs1910 n (A β i)) (t : ℝ≥0)
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 (fun o i => E i o)) :
    primeZmodDef_52 w P n (fun β i => t • A β i) s E = t • primeZmodDef_52 w P n A s E := by
  have h := w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_190 P h7 (a := fun ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A ν.1.1 ν.1.2)
    (fun ν => hA ν.1.1 ν.1.2) t (artin_galois_eq_of_prime_zmod_lem_48 s E hE)
  unfold primeZmodDef_52
  exact h

set_option maxHeartbeats 800000 in
open Classical in
theorem artin_galois_eq_zero_of_prime_zmod_lem_8 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, ConvexMeasureNs1910 n (A β i))
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 (fun o i => E i o)) :
    (primeZmodDef_52 w P n A s E).integrable_integral_eq_of_tendsto_lem = 0 := by
  have h := w.combinatoricsGraphDef_32.convex_measure_eq_zero_of_zmod_lem_16 P h7 (fun ν => hA ν.1.1 ν.1.2) (artin_galois_eq_of_prime_zmod_lem_48 s E hE)
  unfold primeZmodDef_52
  exact h

theorem abs_le_lem_2030 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (x y : M.F) (t : ℝ≥0) :
    dist (t • x) (t • y) = t * dist x y :=
  PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem t x y

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
