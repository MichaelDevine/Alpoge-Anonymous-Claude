module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart15

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem ConvexMeasureNs1910.add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) : ConvexMeasureNs1910 n (a + b) := by
  unfold ConvexMeasureNs1910 at *
  obtain ⟨matrix_eq_lem_2602, ⟨MatrixLinearNs1932, h_step_hyp_42998⟩, matrix_linear_eq_lem_2192, norm_abs_le_lem_50⟩ := ha
  obtain ⟨coreArithmeticDef_2492, ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩, matrixLinearDef_184, surjDef_24⟩ := hb
  refine ⟨fun m => (matrix_eq_lem_2602 m).add (coreArithmeticDef_2492 m), ⟨MatrixLinearNs1932 + matrixDetMatrixDef_18, fun m μ => add_le_add (h_step_hyp_42998 m μ) (h_step_hyp_18248 m μ)⟩,
    fun m μ => add_le_add (matrix_linear_eq_lem_2192 m μ) (matrixLinearDef_184 m μ), fun m hm => ?_⟩
  show a m + b m = 0
  rw [norm_abs_le_lem_50 m hm, surjDef_24 m hm, add_zero]

theorem ConvexMeasureNs1910.smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  unfold ConvexMeasureNs1910 at *
  obtain ⟨matrix_eq_lem_2602, ⟨MatrixLinearNs1932, h_step_hyp_42998⟩, matrix_linear_eq_lem_2192, norm_abs_le_lem_50⟩ := ha
  refine ⟨fun m => (matrix_eq_lem_2602 m).const_smul t, ⟨t * MatrixLinearNs1932, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show t * a m μ ≤ t * MatrixLinearNs1932
    exact mul_le_mul_of_nonneg_left (h_step_hyp_42998 m μ) (by positivity)
  · show t * a (m + 1) μ ≤ t * a m μ
    exact mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_2192 m μ) (by positivity)
  · show t • a m = 0
    rw [norm_abs_le_lem_50 m hm, _root_.smul_zero]

private theorem convex_measure_mem_lem_426 (n : ℕ) : ConvexMeasureNs1910 n 0 := by
  unfold ConvexMeasureNs1910
  exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem convex_measure_prop_lem_1396 {n : ℕ} {ι : Type} (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, ConvexMeasureNs1910 n (f i)) :
    ConvexMeasureNs1910 n (l.map f).sum := by
  induction l with
  | nil => exact convex_measure_mem_lem_426 n
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hl i List.mem_cons_self).add (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem convex_measure_eq_zero_lem_116 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (l : List ι) :
    (l.map fun _ => (0 : X)).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]

theorem Core.convex_measure_eq_lem_590 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W) {ι : Type} (g : ι → c.W'.M.F)
    (l : List ι) : c.convexMeasureDef_4 ((l.map g).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.convexMeasureDef_4 (g i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.convex_measure_eq_zero_lem_332
  | cons i l ih => rw [List.map_cons, List.foldr_cons, c.convex_measure_eq_lem_510, ih, List.map_cons, List.foldr_cons]

theorem convex_measure_eq_of_prime_zmod_lem_48 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ} {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, ConvexMeasureNs1910 n (f i)) :
    primeZmodDef_20 S n (l.map f).sum E = (l.map fun i => primeZmodDef_20 S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.artin_galois_eq_zero_lem_536 S hE
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Cone.convex_measure_eq_lem_6886 S (hl i List.mem_cons_self)
      (convex_measure_prop_lem_1396 f l fun j hj => hl j (List.mem_cons_of_mem _ hj)) hE,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons, List.foldr_cons]

variable (w : CombinatoricsGraphNs232)

theorem CombinatoricsGraphNs232.sum_le_of_matrix_abs_lem_4 (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, ConvexMeasureNs1910 n (a i)) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    w.cone_2 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E = core_arithmetic_prop_lem_1546 s fun i => c i • w.cone_2 P n (a i) E := by
  have h_eq_hyp_9734 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold CombinatoricsGraphNs232.cone_2
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    rw [h_eq_hyp_9734, convex_measure_eq_of_prime_zmod_lem_48 (w.sys P h7) hE _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)]
    show _ = (s.toList.map _).foldr (· ⊞₂ ·) 0
    rw [Core.convex_measure_eq_lem_590]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Cone.artin_galois_mem_lem_746 (w.sys P h7) (ha i (Finset.mem_toList.1 hi)) (c i) hE, Core.convex_measure_eq_zero_lem_566]
  · simp only [dif_neg h7, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
    exact (convex_measure_eq_zero_lem_116 s.toList).symm

theorem CombinatoricsGraphNs232.artin_galois_eq_zero_lem_582 {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.A.M.F) (hy : ∀ i ∈ s, (y i).integrable_integral_eq_of_tendsto_lem = 0) :
    (core_arithmetic_prop_lem_1546 s fun i => c i • y i).integrable_integral_eq_of_tendsto_lem = 0 := by
  show ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0
  have key : ∀ l : List ι, (∀ i ∈ l, (y i).integrable_integral_eq_of_tendsto_lem = 0) → ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro l
    induction l with
    | nil => intro _; exact convex_measure_eq_zero_lem_434
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, hl i List.mem_cons_self,
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

end AnalyticZeroFree
