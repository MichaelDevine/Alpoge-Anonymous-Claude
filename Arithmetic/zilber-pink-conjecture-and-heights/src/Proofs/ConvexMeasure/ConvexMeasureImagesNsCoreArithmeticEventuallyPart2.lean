module

public import Proofs.ConvexMeasure.ConvexMeasureImagesNsImagesConvexMeasure188Part2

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
  obtain ⟨Ω, l, hl, hip⟩ := matrix_exists_of_card_lem (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → norm_integral_eq_of_measurable_lem (((S n).G i).f 0) = norm_integral_eq_of_measurable_lem (((S i).G i).f 0) ∧
      (l n).convexMeasureDef_370 (((S n).G i).f 0) = (l i).convexMeasureDef_370 (((S i).G i).f 0) ∧
      (l n).convexMeasureDef_370 (((S n).G i).h 0) = (l i).convexMeasureDef_370 (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rw [(matrix_linear_le_lem_378 n i h).1, (matrix_linear_le_lem_378 n i h).2, hl, hl, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442]; exact ih
  have keep : ∀ i, (l i).WittSubspacePointsNs4 ((S i).G i) := fun i ↦ convex_measure_prop_lem_598 _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(matrix_linear_le_lem_378 m i hm).1,
      (matrix_linear_le_lem_378 m i hm).2, (convex_measure_eq_lem_916 ((S m).G i).matrix_linear_eq_lem_3368).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem ConvexMeasureNs718.convex_measure_prop_lem_1110 {n : ℕ} {S : AbelianHeightsNs16 K p (n + 1)} {t : MatrixLinearNs10} (h : ConvexMeasureNs718 S.G n t)
    {Ω : ConvexMeasureNs4 K (MatrixLinearNs2728 p)} {l : ConvexMeasureNs552 S.O.a Ω.a} {Y : ℕ → ConvexMeasureNs34 Ω.a}
    (hl : ∀ i ≤ n + 1, l.CoreArithmeticNs3616 (S.G i) (Y i)) : ConvexMeasureNs718 Y n t := by
  cases t
  exacts [fun a b ↦ convex_measure_prop_lem_188 (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).convex_measure_prop_lem_1110 S.O.one (hl _ a.step) (hl _ le_rfl)]

theorem convex_measure_exists_lem_328 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (X : ConvexMeasureNs34 O.a) (τ : ℕ → MatrixLinearNs10) :
    ∃ (Ω : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a Ω.a) (Y : ℕ → ConvexMeasureNs34 Ω.a), d.CoreArithmeticNs3616 X (Y 0) ∧
      (∀ i j, ConvexMeasureNs92 (Y i) (Y j)) ∧ ∀ n, ConvexMeasureNs718 Y n (τ n) := by
  choose T e matrix_linear_le_lem_378 done using fun n (S : AbelianHeightsNs16 K p n) ↦ S.matrix_linear_eq_lem_192
  let S : ∀ n, AbelianHeightsNs16 K p n := fun n ↦
    Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.matrix_linear_eq_lem_12230⟩ (fun n S ↦ T n S (τ n)) n
  obtain ⟨Ω, l, Y, h⟩ := core_arithmetic_eventually_lem_4 S (fun n ↦ e n (S n) (τ n)) fun n ↦ matrix_linear_le_lem_378 n (S n) (τ n)
  refine ⟨Ω, l 0, Y, h 0 0 le_rfl, fun i j ↦ ?_, fun n ↦ (done n _ _).convex_measure_prop_lem_1110 (h (n + 1))⟩
  have a : i ≤ i + j := le_self_add
  exact ((h _ i a).convex_measure_eq_lem_100 (h _ j le_add_self) ((S _).compat i a j le_add_self)).1

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureImagesNs
