module
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2430ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1850SqrtZmodLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure614

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

section ConvexMeasureNs1754

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem matrix_abs_ne_zero_lem {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : sumDef_528 (0 : R) Z = Z := by
  have h1 : matrixDef_820 r (0 : R) = 1 := by
    ext i l
    simp only [matrixDef_820, Matrix.one_apply]
    by_cases h : i = l
    · subst h
      simp
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hl
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]
      · simp [Nat.choose_eq_zero_of_lt hl]
  simp [sumDef_528, h1]

theorem combinatorics_graph_eq_of_zmod_lem_52 (S : WittSubspaceNs1120 D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → AbsAbsStruct r)
    (hb : ∀ φ i, ConvexMeasureNs1910 n (b φ i)) {E : towerBound → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun φ => Cone.ideal_mem_of_mvpoly_poly_lem S n (b φ) fun o l => E o (φ, l)) =
      Cone.ideal_mem_of_mvpoly_poly_lem S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), primeZmodDef_20 S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (hb q.1 q.2))
  rw [Cone.ideal_mem_of_mvpoly_poly_lem, h_step_hyp_57356.core_arithmetic_eq_lem_576 hu]
  rfl

end ConvexMeasureNs1754

theorem combinatorics_graph_prop_of_prime_abs_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (a b : Φ → AbsAbsStruct m) (ha : ∀ φ, IsConvexMeasureEqPred56 n (a φ)) (hb : ∀ φ, IsConvexMeasureEqPred56 n (b φ)) (c : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ φ i j μ, |(c : ℝ) * (a φ i j μ : ℝ) - (b φ i j μ : ℝ)| ≤ δ)
    {E : towerBound → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    dist (c • CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E (some 0)) (CoreArithmeticNs32.primeZmodDef_48 (w := w) P n b E (some 0)) ≤
      δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) := by
  have hX : 0 ≤ (Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
  rw [show δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) =
      Real.sqrt (δ ^ 2 * ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)))) by
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]]
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [CoreArithmeticNs32.primeZmodDef_48, dif_neg h7, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, dist_self]
    exact Real.sqrt_nonneg _
  simp only [CoreArithmeticNs32.primeZmodDef_48, dif_pos h7, IsAbsZmodPropPred8, zmodZmodDef_46, Int.cast_zero, matrix_abs_ne_zero_lem]
  rw [combinatorics_graph_eq_of_zmod_lem_52 _ a (fun φ => ha φ) hE, combinatorics_graph_eq_of_zmod_lem_52 _ b (fun φ => hb φ) hE,
    ← Cone.convex_measure_eq_of_zmod_lem_190 _ (fun q => ha q.1 q.2) c hE]
  have hA : ∀ q : Φ × Fin (m + 1), ConvexMeasureNs1910 n ((c • fun q : Φ × Fin (m + 1) => a q.1 q.2) q) :=
    fun q => ConvexMeasureNs1094.convex_measure_eq_lem_4182 (ha q.1 q.2) c
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [Cone.sum_eq_lem_2412 _ hA (fun q => hb q.1 q.2) hE]
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (δ ^ 2 * Real.log (P : ℕ))) fun q _ => ?_).trans
    (le_of_eq ?_)
  · have h1 := Cone.CoreArithmeticNs2430.convex_measure_le_of_abs_lem_44 (p := (P : ℕ)) (hA q) (hb q.1 q.2) (δ := δ) fun j μ _ => by
      simpa [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] using hab q.1 q.2 j μ
    rw [ConvexMeasureNs1850.log_eq_lem_228] at h1
    exact h1
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576
