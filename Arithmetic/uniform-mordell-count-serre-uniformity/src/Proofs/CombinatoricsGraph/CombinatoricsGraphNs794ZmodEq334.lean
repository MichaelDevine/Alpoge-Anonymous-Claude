module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs794CoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
open CoreArithmeticNs3666 ConvexMeasureNs2026 CoreArithmeticNs170 ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_334 (a : ZMod p) : linear_recurrence_le_lem (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_362 : linear_recurrence_le_lem (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [zmod_eq_lem_334, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_840 : linear_recurrence_le_lem (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [zmod_eq_lem_334, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev convexMeasureDef_14 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem card_zmod_eq_lem_42 : convexMeasureDef_14 K = (convexMeasureDef_14 (ZMod p)).map (linear_recurrence_le_lem p) := by
  classical
  rw [convexMeasureDef_14, convexMeasureDef_14, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088]

theorem card_zmod_eq_lem_24 (K : Type) [Field K] : (convexMeasureDef_14 K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem combinatorics_graph_eq_lem_330 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (i : ℕ) :
    ConvexMeasureNs512 p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  matrix_linear_eq_lem_3368 s s' h := convex_measure_eq_zero_lem_706 (hL.matrix_linear_eq_lem_3368 s s' h) _
  injDef_56 s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := convex_measure_eq_of_zmod_lem_584 p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (linear_recurrence_le_lem p s) (convexMeasureDef_14 (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (convex_measure_prop_of_zmod_lem_98 p i s).1, ← card_zmod_eq_lem_42] at h
    rw [← hL.injDef_56 s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem combinatorics_graph_eq_lem_2590 {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (convexMeasureDef_844 p (convexMeasureDef_14 K) (fun v => FilteredRingGrading.propIndicator (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → CoreArithmeticNs2402 M := fun v => if v = (1 : K) then 0 else FilteredRingGrading.propIndicator (Λ v)
  have drop : convexMeasureDef_844 p (convexMeasureDef_14 K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← inj_eq_lem_210 p z s (by simp)]
    exact convex_measure_eq_lem_1262 p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (convex_measure_le_lem_1128 p (convexMeasureDef_14 K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, FilteredRingGrading.convex_measure_eq_lem_3612, FilteredRingGrading.convex_measure_le_lem_3596] using FilteredRingGrading.convex_measure_le_lem_2472 (z (0 : K)) (z .infty) 1 0
    · simpa [z, FilteredRingGrading.convex_measure_eq_lem_3612, FilteredRingGrading.convex_measure_le_lem_3596] using FilteredRingGrading.convex_measure_le_lem_2472 (z (0 : K)) (z .infty) 0 1
  · by_cases core_arithmetic_eq_lem_15176 : v = (1 : K)
    · simp only [z, core_arithmetic_eq_lem_15176, ite_true, FilteredRingGrading.convex_measure_ne_zero_lem_168, FilteredRingGrading.convex_measure_le_lem_1502]
      split_ifs <;> simp
    · simp [z, core_arithmetic_eq_lem_15176]

variable (hM : M.mass_2 = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem combinatorics_graph_eq_lem_3288 (s : OnePoint K) :
    convexMeasureDef_844 p (convexMeasureDef_14 K) (fun v => FilteredRingGrading.propIndicator (poly_eq_lem_2 M v)) s = (FilteredRingGrading.propIndicator (poly_eq_lem_2 M s)).convex_measure_eq_lem_126 1 := by
  have sup : poly_eq_lem_2 M (0 : K) ⊔ poly_eq_lem_2 M .infty = ⊤ := CoreArithmeticExtendNs4.convex_measure_le_lem_2720 <| by
    have := convex_measure_eq_lem_6674 (poly_eq_lem_2 M (0 : K)) (poly_eq_lem_2 M .infty)
    rw [core_arithmetic_eq_lem_2884 (by simp), convex_measure_eq_zero_lem_754, core_arithmetic_eq_lem_7882 hM, core_arithmetic_eq_lem_7882 hM] at this
    change (CombinatoricsGraphNs350 M).mass_2 ≤ matrixLinearDef_900 _
    rw [core_arithmetic_eq_lem_16452 hM]
    linarith
  refine (FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) ?_).symm
  · rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs with h₁ h₂
    · exact (combinatorics_graph_eq_lem_2590 p sup s).ge.trans (FilteredRingGrading.anti _ (by linarith))
    · refine (card_le_lem_634 p (convexMeasureDef_14 K) (poly_eq_lem_2 M) (fun _ _ => le_rfl) s).trans (FilteredRingGrading.anti _ ?_)
      rw [card_zmod_eq_lem_24]
      push_cast
      linarith
    · exact bot_le
  · have : PlacedTensorLiouville.mass_2 ((CombinatoricsGraphNs350 M).Sub Unit) = 1 := core_arithmetic_eq_lem_16452 hM
    simp only [sum_mem_lem_2038, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.convex_measure_eq_lem_3758, convex_measure_eq_lem_1920, core_arithmetic_eq_lem_7882 hM, this, Finset.sum_const, card_zmod_eq_lem_24]
    norm_num

omit hM in
def coeffAbsSumDef (M : ConvexMeasureNs826.{0} K) (s : OnePoint K) : CoreArithmeticNs2402 (CombinatoricsGraphNs350 M) := det_eq_lem_278 (poly_eq_lem_2 M s)

omit [IsAlgClosed K] in
theorem combinatorics_graph_eq_lem_1168 {s s' : OnePoint K} (h : s ≠ s') : FilteredRingGrading.ConvexMeasureShiftNs (coeffAbsSumDef M s) (coeffAbsSumDef M s') :=
  convex_measure_eq_lem_5568 (L := AbelianHeightsNs22 (CombinatoricsGraphNs350 M)) (core_arithmetic_eq_lem_16452 hM) (core_arithmetic_eq_lem_7882 hM s) (core_arithmetic_eq_lem_7882 hM s') (core_arithmetic_eq_lem_2884 h)

theorem combinatorics_graph_prop_lem_1196 : ConvexMeasureNs512 p (coeffAbsSumDef M) where
  matrix_linear_eq_lem_3368 s s' h := combinatorics_graph_eq_lem_1168 hM ((linear_recurrence_le_lem p).injective.ne h)
  injDef_56 s := by
    refine (sum_mem_lem_660 p (convexMeasureDef_14 K) (fun v => FilteredRingGrading.propIndicator (poly_eq_lem_2 M v)) (linear_recurrence_le_lem p s) fun _ => -(1 / 2)).trans ?_
    rw [combinatorics_graph_eq_lem_3288 p hM, FilteredRingGrading.convex_measure_eq_lem_364, Finset.sum_const, card_zmod_eq_lem_24, coeffAbsSumDef, det_eq_lem_278]
    norm_num

omit [IsAlgClosed K] in
theorem abs_exists_lem_88 : Indep (Set.range ((zmodDef_404 M).app Unit)) {U | ∃ s a, U = (coeffAbsSumDef M s).step a} := by
  refine matrix_linear_prop_lem_1442 hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [coeffAbsSumDef, convex_measure_le_lem_3114]
  split_ifs
  · exact fun _ _ => trivial
  · exact core_arithmetic_eq_lem_4968 f s
  · exact (ConvexMeasureNs104.bot (𝒰 := ∅) Unit).schemes_curves_eq_lem_248 (by simp)

omit [IsAlgClosed K] in
theorem combinatorics_graph_prop_lem_590 (s s' : OnePoint K) (x : CoreArithmeticNs2402 M) :
    FilteredRingGrading.WittSubspacePointsNs4 (coeffAbsSumDef M s) (coeffAbsSumDef M s') (matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 x) := fun a => by
  have meet : ∀ s, val (L := (CombinatoricsGraphNs350 M).Sub Unit) ((zmodDef_404 M).app Unit (x.step a) ⊓ poly_eq_lem_2 M s) =
      val (L := (CombinatoricsGraphNs350 M).Sub Unit) ((zmodDef_404 M).app Unit (x.step a)) / 2 := fun s => by
    have := core_arithmetic_eq_lem_15414 (abs_exists_lem_88 hM) ⟨x.step a, rfl⟩ (T := poly_eq_lem_2 M s) ⟨s, 0, by simp [coeffAbsSumDef, convex_measure_le_lem_3114]⟩
    rw [convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, this, core_arithmetic_eq_lem_7882 hM]
    ring
  exact convex_measure_prop_lem_348 (meet s) (meet s')
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
