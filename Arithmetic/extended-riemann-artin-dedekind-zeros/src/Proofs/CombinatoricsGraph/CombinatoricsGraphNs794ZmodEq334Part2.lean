module
public import Proofs.MatrixLinear.CombinatoricsGraphNs794CoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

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
theorem zmod_eq_lem_362 : linear_recurrence_le_lem (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by
  rw [zmod_eq_lem_334, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem zmod_eq_lem_840 : linear_recurrence_le_lem (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by
  rw [zmod_eq_lem_334, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev convexMeasureDef_14 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem card_zmod_eq_lem_42 : convexMeasureDef_14 K = (convexMeasureDef_14 (ZMod p)).map (linear_recurrence_le_lem p) := by
  classical
  ext v
  simp [convexMeasureDef_14, zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088]

theorem card_zmod_eq_lem_24 (K : Type) [Field K] : (convexMeasureDef_14 K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem combinatorics_graph_eq_lem_330 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (i : ℕ) :
    ConvexMeasureNs512 p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s := by
  have hp : ((p : ℝ≥0) ^ i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨fun s s' h => (hL.matrix_linear_eq_lem_3368 s s' h).smul _, fun s => ?_⟩
  have h := convex_measure_eq_of_zmod_lem_584 p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (linear_recurrence_le_lem p s) (convexMeasureDef_14 (ZMod p)) i
  simp only [smul_smul, mul_inv_cancel₀ hp, one_smul, (convex_measure_prop_of_zmod_lem_98 p i s).1, ← card_zmod_eq_lem_42] at h
  rw [← hL.injDef_56 s, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

omit [Algebra (ZMod p) K] in
theorem combinatorics_graph_eq_lem_2590 {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (convexMeasureDef_844 p (convexMeasureDef_14 K) (fun v => FilteredRingGrading.propIndicator (Λ v)) s).step 1 = ⊤ := by
  classical
  let Λ' v := if v = ((1 : K) : OnePoint K) then ⊥ else Λ v
  have h0 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  have h1 : ((1 : K) : OnePoint K) ≠ .infty := by simp
  have h_eq_hyp_8132 : Λ' (0 : K) = Λ (0 : K) ∧ Λ' .infty = Λ .infty :=
      ⟨by simp [Λ', h0], by simp [Λ', h1.symm]⟩
  have hle := convex_measure_le_lem_1128 p (convexMeasureDef_14 K) (fun v => FilteredRingGrading.propIndicator (Λ' v)) (fun v => FilteredRingGrading.propIndicator (Λ v)) s
      (fun v _ a => by
    by_cases core_arithmetic_eq_lem_15176 : v = ((1 : K) : OnePoint K) <;> simp only [Λ', core_arithmetic_eq_lem_15176, ↓reduceIte, FilteredRingGrading.convex_measure_le_lem_1502] <;>
      split_ifs <;> simp) 1
  rw [convex_measure_eq_lem_1262 p _ s (N := {((0 : K) : OnePoint K), .infty})
      (by simp [convexMeasureDef_14, Finset.insert_subset_iff])
    (fun v core_arithmetic_eq_lem_15176 hv' =>
        by simp_all [convexMeasureDef_14, Λ', FilteredRingGrading.convex_measure_eq_zero_lem_478]), inj_eq_lem_210 p _ s (by simp), FilteredRingGrading.convex_measure_prop_lem_1492] at hle
  refine eq_top_iff.2 (le_trans (le_iInf₂ fun c hc => ?_) hle)
  rw [← h, ← h_eq_hyp_8132.1, ← h_eq_hyp_8132.2]
  have hc1 : c ≤ 1 := le_of_lt hc
  refine sup_le (le_trans ?_ (le_iSup _ 1)) (le_trans ?_ (le_iSup _ (c - 1)))
  · norm_num [FilteredRingGrading.convex_measure_le_lem_1502, hc1]
  · norm_num [FilteredRingGrading.convex_measure_le_lem_1502, hc1]

variable (hM : M.mass_2 = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem combinatorics_graph_eq_lem_3288 (s : OnePoint K) :
    convexMeasureDef_844 p (convexMeasureDef_14 K) (fun v => FilteredRingGrading.propIndicator (poly_eq_lem_2 M v)) s = (FilteredRingGrading.propIndicator (poly_eq_lem_2 M s)).convex_measure_eq_lem_126 1 := by
  have h0 : ((0 : K) : OnePoint K) ≠ .infty := by simp
  have top : poly_eq_lem_2 M (0 : K) ⊔ poly_eq_lem_2 M .infty = ⊤ := CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (le_of_eq (by
    have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (poly_eq_lem_2 M (0 : K)) (poly_eq_lem_2 M .infty)
    rw [core_arithmetic_eq_lem_2884 h0, CoreArithmeticExtendNs4.val_bot, add_zero] at this
    rw [this]
    change (CombinatoricsGraphNs350 M).mass_2 = matrixLinearDef_900 (poly_eq_lem_2 M _) + matrixLinearDef_900 (poly_eq_lem_2 M _)
    rw [core_arithmetic_eq_lem_16452 hM, core_arithmetic_eq_lem_7882 hM, core_arithmetic_eq_lem_7882 hM]
    norm_num))
  refine (FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs with h1 h2
    · rw [← combinatorics_graph_eq_lem_2590 p top s]
      exact (convexMeasureDef_844 p _ _ s).anti (by linarith : a ≤ 1)
    · have := card_le_lem_634 p (convexMeasureDef_14 K) (poly_eq_lem_2 M) (X := coreArithmeticDef_2184 M) (fun v _ => le_rfl) s
      rw [card_zmod_eq_lem_24] at this
      exact le_trans this ((convexMeasureDef_844 p _ _ s).anti (by norm_num; linarith))
    · exact bot_le
  · rw [sum_mem_lem_2038, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.convex_measure_eq_lem_3758, Finset.sum_congr rfl fun v _ => FilteredRingGrading.convex_measure_eq_lem_3758 _]
    change ∑ v ∈ convexMeasureDef_14 K, matrixLinearDef_900 (poly_eq_lem_2 M v) = matrixLinearDef_900 (poly_eq_lem_2 M s) + 1 * (CombinatoricsGraphNs350 M).mass_2
    simp [core_arithmetic_eq_lem_7882 hM, core_arithmetic_eq_lem_16452 hM]
    norm_num

omit hM in
def coeffAbsSumDef (M : ConvexMeasureNs826.{0} K) (s : OnePoint K) : CoreArithmeticNs2402 (CombinatoricsGraphNs350 M) := det_eq_lem_278 (poly_eq_lem_2 M s)

omit [IsAlgClosed K] in
theorem combinatorics_graph_eq_lem_1168 {s s' : OnePoint K} (h : s ≠ s') : FilteredRingGrading.ConvexMeasureShiftNs (coeffAbsSumDef M s) (coeffAbsSumDef M s') :=
  convex_measure_eq_lem_5568 (L := AbelianHeightsNs22 (CombinatoricsGraphNs350 M)) (core_arithmetic_eq_lem_16452 hM) (core_arithmetic_eq_lem_7882 hM s) (core_arithmetic_eq_lem_7882 hM s') (core_arithmetic_eq_lem_2884 h)

theorem combinatorics_graph_prop_lem_1196 : ConvexMeasureNs512 p (coeffAbsSumDef M) := by
  refine ⟨fun s s' h => combinatorics_graph_eq_lem_1168 hM ((linear_recurrence_le_lem p).injective.ne h), fun s => ?_⟩
  change convexMeasureDef_844 p (convexMeasureDef_14 K) (fun v => (FilteredRingGrading.propIndicator (poly_eq_lem_2 M v)).convex_measure_eq_lem_126 (-(1 / 2))) _ = _
  rw [sum_mem_lem_660, combinatorics_graph_eq_lem_3288 p hM, FilteredRingGrading.convex_measure_eq_lem_364, Finset.sum_const, card_zmod_eq_lem_24]
  simp only [coeffAbsSumDef, det_eq_lem_278]
  norm_num

omit [IsAlgClosed K] in
theorem abs_exists_lem_88 : Indep (Set.range ((zmodDef_404 M).app Unit)) {U | ∃ s a, U = (coeffAbsSumDef M s).step a} := by
  refine matrix_linear_prop_lem_1442 hM fun f U hU => ?_
  obtain ⟨s, a, rfl⟩ := hU
  rw [coeffAbsSumDef, convex_measure_le_lem_3114]
  split_ifs
  · exact fun x _ => by simp
  · exact core_arithmetic_eq_lem_4968 f s
  · exact fun x hx => by simp_all; exact funext fun _ => map_zero _

omit [IsAlgClosed K] in
theorem combinatorics_graph_prop_lem_590 (s s' : OnePoint K) (x : CoreArithmeticNs2402 M) :
    FilteredRingGrading.WittSubspacePointsNs4 (coeffAbsSumDef M s) (coeffAbsSumDef M s') (matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 x) := fun a => by
  have h t : val ((zmodDef_404 M).app Unit (x.step a) ⊓ poly_eq_lem_2 M t) =
      val ((zmodDef_404 M).app Unit (x.step a)) / 2 := by
    have := core_arithmetic_eq_lem_15414 (S := (zmodDef_404 M).app Unit (x.step a)) (T := poly_eq_lem_2 M t) (abs_exists_lem_88 hM)
      ⟨_, rfl⟩ ⟨t, 1 / 2, by rw [coeffAbsSumDef, convex_measure_le_lem_3114]; norm_num⟩
    rw [core_arithmetic_eq_lem_7882 hM] at this
    change matrixLinearDef_900 _ = matrixLinearDef_900 _ / 2
    rw [this]
    ring
  exact convex_measure_prop_lem_348 (h s) (h s')
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
