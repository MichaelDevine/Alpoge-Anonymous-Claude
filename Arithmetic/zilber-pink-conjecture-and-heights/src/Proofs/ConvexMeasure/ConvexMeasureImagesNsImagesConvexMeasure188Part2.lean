module

public import Proofs.ConvexMeasure.MatrixLinearNs370NormLe278Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureImagesNs
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
theorem convex_measure_prop_lem_188 {d : ConvexMeasureNs552 a b} {X Y Z : ConvexMeasureNs34 a} {X' Y' Z' : ConvexMeasureNs34 b} (h : ConvexMeasureNs1172 X Y Z)
    (hX : d.CoreArithmeticNs3616 X X') (hY : d.CoreArithmeticNs3616 Y Y') (IsConvexMeasureExistsPred82 : d.CoreArithmeticNs3616 Z Z') : ConvexMeasureNs1172 X' Y' Z' := by
  have hc := (hX.convex_measure_eq_lem_100 hY h.1).1
  have hs := hX.core_arithmetic_prop_lem_8 hY h (convex_measure_eq_lem_3594 hc)
  exact ⟨hc, IsConvexMeasureExistsPred82.1.trans hs.1.symm, IsConvexMeasureExistsPred82.2.trans hs.2.symm⟩
theorem convex_measure_prop_lem_598 (d : ConvexMeasureNs552 a b) (X : ConvexMeasureNs34 a)
    (h : tensorLiouvilleDef_126 (d.convexMeasureDef_370 (X.f 0)) (d.convexMeasureDef_370 (X.h 0)) = -norm_integral_eq_of_measurable_lem (X.f 0) ^ 2) : d.WittSubspacePointsNs4 X :=
  convex_measure_eq_zero_lem_138 (by rw [ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, (convex_measure_eq_lem_916 X.matrix_linear_eq_lem_3368).1])
    (by rw [h, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442])
end Images

inductive MatrixLinearNs10 : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty MatrixLinearNs10 := ⟨.adj 0⟩
theorem convex_measure_exists_lem_342 : ∃ τ : ℕ → MatrixLinearNs10, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat MatrixLinearNs10
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

structure AbelianHeightsNs16 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)
  G : ℕ → ConvexMeasureNs34 O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, ConvexMeasureNs92 (G i) (G j)
section Snoc
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {G : ℕ → ConvexMeasureNs34 a} {n : ℕ} {W : ConvexMeasureNs34 a}
def IsConvexMeasureLePred4 (G : ℕ → ConvexMeasureNs34 a) (n : ℕ) (W : ConvexMeasureNs34 a) (i : ℕ) : ConvexMeasureNs34 a := if i ≤ n then G i else W
theorem convex_measure_eq_lem_3552 {i : ℕ} (h : i ≤ n) : IsConvexMeasureLePred4 G n W i = G i := ite_eq_left h
theorem convex_measure_le_lem_50 : IsConvexMeasureLePred4 G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
theorem convex_measure_prop_lem_396 (h : ∀ i ≤ n, ∀ j ≤ n, ConvexMeasureNs92 (G i) (G j)) (hW : ∀ i ≤ n, ConvexMeasureNs92 (G i) W)
    (i j : ℕ) : ConvexMeasureNs92 (IsConvexMeasureLePred4 G n W i) (IsConvexMeasureLePred4 G n W j) := by
  unfold IsConvexMeasureLePred4; split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.matrix_linear_eq_lem_12230]
private theorem abs_zmod_le_lem_8 {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) (s : ℝ≥0) : ConvexMeasureNs92 (s • X) Y :=
  ⟨Y.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 h.1 s, Y.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 h.2.1 s, Y.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 h.2.2.1 s,
    Y.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 h.2.2.2 s⟩
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def ConvexMeasureNs718 {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (G : ℕ → ConvexMeasureNs34 a) (n : ℕ) : MatrixLinearNs10 → Prop
  | .comb i j s t => i ≤ n → j ≤ n → ConvexMeasureNs1172 ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → ConvexMeasureNs2172 (G i) (G (n + 1))
private theorem convex_measure_exists_lem_462 {n : ℕ} (S : AbelianHeightsNs16 K p n) (W : ConvexMeasureNs34 S.O.a) (hW : ∀ i ≤ n, ConvexMeasureNs92 (S.G i) W)
    (t : MatrixLinearNs10) (h : ConvexMeasureNs718 (IsConvexMeasureLePred4 S.G n W) n t) : ∃ (T : AbelianHeightsNs16 K p (n + 1)) (d : ConvexMeasureNs552 S.O.a T.O.a),
      (∀ i ≤ n, d.CoreArithmeticNs3616 (S.G i) (T.G i)) ∧ ConvexMeasureNs718 T.G n t :=
  ⟨⟨S.O, IsConvexMeasureLePred4 S.G n W, fun i _ j _ => convex_measure_prop_lem_396 S.compat hW i j⟩, (ConvexMeasureNs142.core_arithmetic_eq_lem_114 _).core_arithmetic_le_of_poly_lem_2,
    fun i hi => by dsimp only; rw [convex_measure_eq_lem_3552 hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem AbelianHeightsNs16.matrix_linear_eq_lem_192 {n : ℕ} (S : AbelianHeightsNs16 K p n) (t : MatrixLinearNs10) : ∃ (T : AbelianHeightsNs16 K p (n + 1)) (d : ConvexMeasureNs552 S.O.a T.O.a),
    (∀ i ≤ n, d.CoreArithmeticNs3616 (S.G i) (T.G i)) ∧ ConvexMeasureNs718 T.G n t := by
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine convex_measure_exists_lem_462 S (ConvexMeasureNs34.box _ _ hc) (fun k hk => ?_) _ fun _ _ => ?_
      · exact ((convex_measure_eq_lem_3594 hc).convex_measure_eq_lem_100 (abs_zmod_le_lem_8 (S.compat i hij.1 k hk) _)
          (abs_zmod_le_lem_8 (S.compat j hij.2 k hk) _)).symm
      · rw [convex_measure_le_lem_50, convex_measure_eq_lem_3552 hij.1, convex_measure_eq_lem_3552 hij.2]; exact convex_measure_eq_lem_3594 hc
    · exact convex_measure_exists_lem_462 S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _
        fun hi hj => (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, h_mem_hyp_1152⟩ := IsProdAbsSumPropPred S.O (fun k : Fin (n + 1) => S.G k) (fun k l =>
        S.compat k (Nat.le_of_lt_succ k.2) l (Nat.le_of_lt_succ l.2)) ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k => if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ => ?_⟩, d,
        fun k hk => ?_, fun _ => ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).convex_measure_eq_lem_100 (hd ⟨l, hl⟩)
          (S.compat k (Nat.le_of_lt_succ hk) l (Nat.le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.matrix_linear_eq_lem_12230]
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hk)]
        exact hd ⟨k, Nat.lt_succ_of_le hk⟩
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact h_mem_hyp_1152
    · exact convex_measure_exists_lem_462 S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _ fun h => (hi h).elim

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureImagesNs
