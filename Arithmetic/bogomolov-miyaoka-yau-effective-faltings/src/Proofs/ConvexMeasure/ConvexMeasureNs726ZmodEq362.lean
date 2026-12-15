module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart21
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart20
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs726
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section CombinatoricsGraphNs822
omit [CharP K p] [IsAlgClosed K]
theorem zmod_eq_lem_362 : linear_recurrence_le_lem (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
theorem zmod_eq_lem_840 : linear_recurrence_le_lem (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def convexMeasureDef_14 : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_zmod_eq_lem_24 : (convexMeasureDef_14 p).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨(0 : ZMod p), (1 : ZMod p), _, by simp, OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _, by unfold convexMeasureDef_14; congr⟩

open Classical in
theorem convex_measure_eq_lem_7656 : (convexMeasureDef_14 p).map (linear_recurrence_le_lem (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  ext v
  simp only [convexMeasureDef_14, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088, eq_comm]
end CombinatoricsGraphNs822

theorem convex_measure_eq_lem_588 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L) (j : ℕ) :
    ∃ S : ConvexMeasureNs906 M, (∀ y, IsConvexMeasureEqPred28 L y → ∀ a, S.CoreArithmeticNs50 (y.step a)) ∧
      (∀ i : ℤ, S.toCoreArithmeticNs506.suppSumProdDef i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toCoreArithmeticNs506.suppSumProdDef i).matrixLinearDef_58 (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have h_eq_hyp_7248 : FilteredRingGrading.ConvexMeasureShiftNs (L (0 : K)) (L OnePoint.infty) :=
    zmod_eq_lem_362 (K := K) p ▸ hL.matrix_linear_eq_lem_3368 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ : FilteredRingGrading.ConvexMeasureShiftNs (L (1 : K)) (L OnePoint.infty) :=
    zmod_eq_lem_840 (K := K) p ▸ hL.matrix_linear_eq_lem_3368 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂ : FilteredRingGrading.ConvexMeasureShiftNs (L (1 : K)) (L (0 : K)) :=
    zmod_eq_lem_840 (K := K) p ▸ zmod_eq_lem_362 (K := K) p ▸ hL.matrix_linear_eq_lem_3368 (1 : ZMod p) (0 : ZMod p) (by simp)
  have a₀ : ∀ a, (L (0 : K)).schemes_curves_eq_lem_2 {a} = 0 := zmod_eq_lem_362 (K := K) p ▸ ha (0 : ZMod p)
  have a₁ : ∀ a, (L (1 : K)).schemes_curves_eq_lem_2 {a} = 0 := zmod_eq_lem_840 (K := K) p ▸ ha (1 : ZMod p)
  obtain ⟨G, ge, lt, artin_galois_exists_of_submodule_lem⟩ := convex_measure_eq_lem_7204 h_eq_hyp_7248 (inv_pos.2 pos)
  simp only [← div_eq_mul_inv, a₀, forall_const] at ge lt
  have ge' : ∀ i : ℤ, G.suppSumProdDef (-i) = (L (0 : K)).step (-(i / p ^ j)) := fun i => by rw [ge, Int.cast_neg, neg_div]
  let P : ℤ → AbelianHeightsNs22 M := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := fun i i' h => (L (1 : K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁, k₂⟩ := convex_measure_le_lem_2534 G P anti fun n i => by
    simpa only [P, Int.cast_sub, Int.cast_natCast, sub_div] using
      hL.convex_measure_eq_lem_1400 p ha j G (fun i => ⟨ge i, lt i⟩) n (i / p ^ j)
  obtain ⟨S, rfl, flag, schemes_curves_eq_lem_248⟩ := convex_measure_eq_lem_5654 G P anti (fun i => lt i ▸ o₁.convex_measure_prop_lem_14 (a₁ _))
    (fun i => ge' i ▸ o₂.convex_measure_prop_lem_14 (a₁ _)) k₁ k₂
  obtain ⟨S, rfl⟩ := S.convex_measure_le_lem_848
  refine ⟨S, fun y hy a => schemes_curves_eq_lem_248 _ (artin_galois_exists_of_submodule_lem _ (hy.2.1 a)) (fun i => ?_) fun i => ?_, ge, flag, lt⟩
  · rw [lt]
    exact (o₁.convex_measure_iff_lem_22 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.convex_measure_iff_lem_22 _).1 (hy.1 a).symm _ (a₁ _)

theorem convex_measure_le_lem_358 {L : Type*} [CoreArithmeticExtendNs4 L] {x w : FilteredRingGrading L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(mass_2 L) / Q := by
  have pos : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine FilteredRingGrading.convex_measure_le_lem_1622 (by positivity) (fun a => ?_) fun a => ?_
  · rw [step, FilteredRingGrading.convex_measure_eq_zero_lem_412]
    refine x.anti ?_
    rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, step]
    refine x.anti ?_
    rw [div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a * Q - 1 / 2 - 1 / 2)]

omit [IsAlgClosed K] in
theorem zmod_eq_lem_644 (S : CoreArithmeticNs3906 M) (a : ℝ) : S.CoreArithmeticNs50 ((0 : CoreArithmeticNs2402 M).step a) := by
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact ⟨fun _ => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le, fun _ => ⟨(CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le, (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le⟩⟩

theorem convex_measure_eq_of_zmod_lem_354 (S : ConvexMeasureNs906 M) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p ((convexMeasureDef_14 p).map (linear_recurrence_le_lem p)) S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s) = S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s) := by
  obtain ⟨abelian_heights_eq_lem_3072, line⟩ := card_lt_lem_54 (convexMeasureDef_14 p) 1 (by norm_num [card_zmod_eq_lem_24]) le_rfl
  have one : zmodZmodDef_264 (convexMeasureDef_14 p) 1 = 1 := NNReal.eq (by rw [abelian_heights_eq_lem_3072, card_zmod_eq_lem_24]; norm_num)
  have := S.convex_measure_eq_of_prime_lem_8 p (convexMeasureDef_14 p) (fun _ => 0) (fun _ _ => zmod_eq_lem_644 _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show zmodZmodDef_106 _ _ = 1 from one, show zmodZmodDef_230 _ _ = id from line (one_pos.trans_eq one.symm), sum_eq_zero_lem_204] at this
  simpa using this

theorem convex_measure_eq_of_zmod_lem_504 (S : ConvexMeasureNs906 M) (j : ℕ) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p ((convexMeasureDef_14 p).map (linear_recurrence_le_lem p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 v) (linear_recurrence_le_lem p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s) := by
  have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := convex_measure_eq_of_zmod_lem_584 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 v) (linear_recurrence_le_lem p s) (convexMeasureDef_14 p) j
  simp only [(convex_measure_prop_of_zmod_lem_98 p j s).1, smul_smul, mul_inv_cancel₀ ne, one_smul] at this
  rw [← convex_measure_eq_of_zmod_lem_354 p S s, this, smul_smul, inv_mul_cancel₀ ne, one_smul]

theorem convex_measure_le_lem_848 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L) (j : ℕ) :
    ∃ S : ConvexMeasureNs906 M, (∀ y, IsConvexMeasureEqPred28 L y → ∀ a, S.CoreArithmeticNs50 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s)) ≤ 3 / 2 * √M.mass_2 / p ^ j := by
  obtain ⟨S, schemes_curves_eq_lem_248, f₀, f₁, f₂⟩ := convex_measure_eq_lem_588 p hL ha j
  have pos : (0 : ℝ≥0) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
  have sum_ne_zero_of_abs_lem : ∀ v ∈ (convexMeasureDef_14 p).map (linear_recurrence_le_lem (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 v) (L v) ≤ 1 / 2 * √M.mass_2 / p ^ j := fun v core_arithmetic_eq_lem_15176 => by
    refine (convex_measure_le_lem_358 pos fun a => ?_).trans_eq (by simp [ConvexMeasureNs826.sum_mem_lem_2074])
    simp only [convex_measure_eq_lem_7656, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
    push_cast
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
    · rw [S.convex_measure_eq_lem_1784, CoreArithmeticNs506.convex_measure_eq_lem_3514, f₀]
    · rw [S.convex_measure_eq_lem_6986, f₁]
    · rw [S.convex_measure_eq_lem_4658, CoreArithmeticNs506.convex_measure_eq_lem_2332, f₂, Int.cast_neg, neg_div, neg_neg]
  refine ⟨S, schemes_curves_eq_lem_248, fun s => ?_⟩
  rw [← convex_measure_eq_of_zmod_lem_504, ← hL.injDef_56 s, ← convex_measure_eq_lem_7656 p]
  refine (sum_eq_zero_lem_60 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ sum_ne_zero_of_abs_lem).trans_eq ?_)
  rw [Finset.card_map, card_zmod_eq_lem_24, nsmul_eq_mul]
  push_cast
  ring
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs726
