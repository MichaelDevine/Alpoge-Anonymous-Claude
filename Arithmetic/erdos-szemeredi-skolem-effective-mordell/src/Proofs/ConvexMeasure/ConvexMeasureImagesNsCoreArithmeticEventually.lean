module

public import Proofs.ConvexMeasure.ConvexMeasureImagesNsImagesConvexMeasure188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureImagesNs
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem core_arithmetic_eventually_lem_4 (S : ∀ n, AbelianHeightsNs16 K p n) (d : ∀ n, ConvexMeasureNs552 (S n).O.a (S (n + 1)).O.a)
    (matrix_linear_le_lem_378 : ∀ n, ∀ i ≤ n, (d n).CoreArithmeticNs3616 ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (l : ∀ n, ConvexMeasureNs552 (S n).O.a Ω.a) (Y : ℕ → ConvexMeasureNs34 Ω.a),
      ∀ n, ∀ i ≤ n, (l n).CoreArithmeticNs3616 ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, comm, hip⟩ := matrix_exists_of_card_lem (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, norm_integral_eq_of_measurable_lem (((S n).G i).f 0) = norm_integral_eq_of_measurable_lem (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(matrix_linear_le_lem_378 n i hn).1, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, ih]
  have polynomial_rings_prop_lem_2038 : ∀ i, (l i).WittSubspacePointsNs4 ((S i).G i) := fun i =>
    convex_measure_prop_lem_598 _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(matrix_linear_le_lem_378 n i hn).1, (matrix_linear_le_lem_378 n i hn).2, by rw [← norm i n hn]; exact (convex_measure_eq_lem_916 ((S n).G i).matrix_linear_eq_lem_3368).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (polynomial_rings_prop_lem_2038 i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact convex_measure_eq_lem_5780 _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (matrix_linear_le_lem_378 n i hn).1, comm], by rw [ih.2, (matrix_linear_le_lem_378 n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem ConvexMeasureNs718.convex_measure_prop_lem_1110 {n : ℕ} {S : AbelianHeightsNs16 K p (n + 1)} {t : MatrixLinearNs10} (h : ConvexMeasureNs718 S.G n t) {Ω : ConvexMeasureNs4 K (MatrixLinearNs2728 p)}
    {l : ConvexMeasureNs552 S.O.a Ω.a} {Y : ℕ → ConvexMeasureNs34 Ω.a} (hl : ∀ i ≤ n + 1, l.CoreArithmeticNs3616 (S.G i) (Y i)) : ConvexMeasureNs718 Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => convex_measure_prop_lem_188 (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).convex_measure_prop_lem_1110 S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem convex_measure_exists_lem_328 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (X : ConvexMeasureNs34 O.a) (τ : ℕ → MatrixLinearNs10) :
    ∃ (Ω : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a Ω.a) (Y : ℕ → ConvexMeasureNs34 Ω.a), d.CoreArithmeticNs3616 X (Y 0) ∧
      (∀ i j, ConvexMeasureNs92 (Y i) (Y j)) ∧ ∀ n, ConvexMeasureNs718 Y n (τ n) := by
  choose next d matrix_linear_le_lem_378 done using fun n (S : AbelianHeightsNs16 K p n) => S.matrix_linear_eq_lem_192 (τ n)
  let S : ∀ n, AbelianHeightsNs16 K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.matrix_linear_eq_lem_12230⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := core_arithmetic_eventually_lem_4 S (fun n => d n (S n)) fun n => matrix_linear_le_lem_378 n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).convex_measure_prop_lem_1110 (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).convex_measure_eq_lem_100 (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureImagesNs
